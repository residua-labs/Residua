/* Native execution host on the wasmtime v50.0.1 C API for FRONTEND-BOOT-1.
 * Provenance: derived from rsd/seed-host.c (SEED-HOST-SHA256SUMS, wasmtime
 * engine/store/.cwasm precompile cache/1.5 GiB pthread stack) and from
 * reports/frontend-boot/SeedWasmEdge.c (rsc-entry and runtime-code-rows ABI).
 *
 * Legacy exception-handling modules emitted by rsc are recoded upstream by
 * `wasm-opt --all-features <in.wasm> --translate-to-exnref -o <out.wasm>`
 * (binaryen version_133, BINARYEN-SHA256SUMS), then run natively here. */
#define _POSIX_C_SOURCE 200809L
#include <wasmtime.h>
#include "../../bootstrap/wasm0/Sha256.h"
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/stat.h>

static int host_argc;
static char **host_argv;
static int host_rc = 1;
static wasmtime_context_t *CTX;
static wasmtime_memory_t MEM;
static uint8_t *mem_data;
static size_t mem_size;
static uint64_t cursor = 65536;

_Noreturn static void fail(const char *reason) {
  fprintf(stderr, "%s\n", reason);
  exit(2);
}

static uint64_t now_ns(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("seed_clock");
  return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void refresh_mem(void) {
  mem_data = wasmtime_memory_data(CTX, &MEM);
  mem_size = wasmtime_memory_data_size(CTX, &MEM);
}

static void address(uint64_t p, unsigned size) {
  if ((p & 7) || p > mem_size || size > mem_size - p)
    fail("seed_pointer");
}

static uint64_t read64(uint64_t p) {
  uint64_t v;
  address(p, 8);
  memcpy(&v, mem_data + p, 8);
  return v;
}

static void write64(uint64_t p, uint64_t v) {
  address(p, 8);
  memcpy(mem_data + p, &v, 8);
}

static void wt_fail(const char *where, wasmtime_error_t *err, wasm_trap_t *trap) {
  wasm_byte_vec_t msg;
  if (err) {
    wasmtime_error_message(err, &msg);
    wasmtime_error_delete(err);
  } else {
    wasm_trap_message(trap, &msg);
    wasm_trap_delete(trap);
  }
  fprintf(stderr, "%s: %.*s\n", where, (int)msg.size, msg.data);
  wasm_byte_vec_delete(&msg);
  exit(2);
}

static void grow_to_pages(uint64_t pages) {
  uint64_t have = wasmtime_memory_size(CTX, &MEM);
  if (pages > have) {
    uint64_t prev;
    wasmtime_error_t *err = wasmtime_memory_grow(CTX, &MEM, pages - have, &prev);
    if (err) wt_fail("seed_memory_grow", err, NULL);
    refresh_mem();
  }
}

static uint64_t cell(uint64_t objects, uint64_t tag, uint64_t a, uint64_t b) {
  if (cursor > UINT64_MAX - 32 || cursor + 32 > mem_size)
    fail("seed_input_memory_size");
  uint64_t p = cursor + 8;
  cursor += 32;
  write64(p - 8, 0);
  write64(p, (objects << 48) | (tag << 56));
  write64(p + 8, a);
  write64(p + 16, b);
  return p;
}

static uint64_t compiler_mode_word(void) {
  const char *setting = getenv("FRONTEND_BOOT_RSC_WORD");
  uint64_t word = 14274;
  if (setting && *setting) {
    char *end = NULL;
    word = strtoull(setting, &end, 10);
    if (end == setting || *end) fail("seed_compiler_mode");
  }
  if (word != 14274 && word != 47042) fail("seed_compiler_mode");
  unsigned digits[8], count = 0;
  do {
    digits[count++] = (unsigned)(word & 255);
    word >>= 8;
  } while (word);
  uint64_t value = 1;
  while (count) value = cell(1, 1, value, digits[--count]);
  return value;
}

static void expect_object(uint64_t p, uint64_t tag) {
  if (p < 65536 || read64(p) >> 48 != tag) fail("seed_output_object");
}

static unsigned output_byte(uint64_t p) {
  expect_object(p, 1);
  if (read64(p + 16) & 255) fail("seed_output_negative");
  uint64_t digits = read64(p + 8);
  if (digits == 1) return 0;
  expect_object(digits, 257);
  uint64_t byte = read64(digits + 16);
  if (byte == 0 || byte > 255 || read64(digits + 8) != 1)
    fail("seed_output_digit");
  return (unsigned)byte;
}

static void runtime_reserve(uint64_t cells) {
  if (cells > (UINT64_MAX - cursor) / 32) fail("runtime_code_input_size");
  uint64_t end = cursor + 32 * cells;
  uint64_t pages = (end + 65535) / 65536;
  grow_to_pages(pages);
}

static int runtime_read_word(FILE *input, uint64_t *out) {
  int ch;
  do {
    ch = getc_unlocked(input);
    if (ch == EOF) {
      if (ferror(input)) fail("runtime_code_input_read");
      return 0;
    }
  } while (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '\f' || ch == '\v');
  if (ch < '0' || ch > '9') fail("runtime_code_input_word");
  uint64_t value = 0;
  for (;;) {
    unsigned digit = (unsigned)(ch - '0');
    if (value > (UINT64_MAX - digit) / 10) fail("runtime_code_input_word");
    value = 10 * value + digit;
    ch = getc_unlocked(input);
    if (ch == EOF) {
      if (ferror(input)) fail("runtime_code_input_read");
      break;
    }
    if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '\f' || ch == '\v')
      break;
    if (ch < '0' || ch > '9') fail("runtime_code_input_word");
  }
  *out = value;
  return 1;
}

static uint64_t runtime_input_word(FILE *input) {
  uint64_t value;
  if (!runtime_read_word(input, &value)) fail("runtime_code_input_truncated");
  return value;
}

static int runtime_value(wasmtime_instance_t *inst, uint32_t entry, int64_t fuel,
                         uint64_t env, int print_entry) {
  char entry_name[16];
  snprintf(entry_name, sizeof(entry_name), "f%" PRIu32, entry);
  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(CTX, inst, entry_name, strlen(entry_name), &item) ||
      item.kind != WASMTIME_EXTERN_FUNC)
    fail("runtime_code_export_entry");
  wasmtime_func_t fn = item.of.func;

  write64(24, cursor);
  write64(32, mem_size);
  write64(40, 0);
  write64(48, 0);
  write64(120, UINT64_MAX);
  write64(128, UINT64_MAX);
  write64(632, cursor - 65536);
  write64(640, cursor - 65536);
  int64_t vm_fuel = fuel > 0 && fuel < INT64_MAX / 64 ? fuel * 64 + 65536 : 4096;

  wasmtime_val_t avals[4], rvals[1];
  for (int i = 0; i < 4; ++i) avals[i].kind = WASMTIME_I64;
  avals[0].of.i64 = 24;
  avals[1].of.i64 = vm_fuel;
  avals[2].of.i64 = fuel;
  avals[3].of.i64 = (int64_t)env;

  wasm_trap_t *trap = NULL;
  wasmtime_error_t *err = wasmtime_func_call(CTX, &fn, avals, 4, rvals, 1, &trap);
  if (err) wt_fail("runtime_code_execute", err, NULL);
  if (trap) wt_fail("runtime_code_trap", NULL, trap);

  refresh_mem();
  int64_t tag = rvals[0].of.i64;
  uint64_t status = read64(40), detail = read64(48), present = read64(120);
  if (tag || status || detail || present > 1) {
    fprintf(stderr, "runtime_code entry=%s tag=%" PRId64 " status=%" PRIu64
            " detail=%" PRIu64 " present=%" PRIu64 "\n", entry_name,
            tag, status, detail, present);
    return 1;
  }
  uint64_t next_cursor = read64(24);
  if (next_cursor < 65536 || next_cursor > mem_size)
    fail("runtime_code_cursor");
  cursor = next_cursor;
  if (print_entry) printf("%" PRIu32 "\t", entry);
  printf("%" PRId64 "\t", fuel);
  if (!present) {
    puts("none");
    return 0;
  }
  uint64_t output = read64(128);
  uint64_t count = 0;
  while (output != 1) {
    if (count >= mem_size / 32) fail("runtime_code_list_cycle");
    expect_object(output, 257);
    printf("%s%" PRIu64, count++ == 0 ? "" : ",", read64(output + 16));
    output = read64(output + 8);
  }
  putchar('\n');
  return 0;
}

static int runtime_code_rows(wasmtime_instance_t *inst, const char *path) {
  FILE *input = fopen(path, "rb");
  if (!input) fail("runtime_code_input");
  uint64_t entry;
  int seen = 0, rc = 0;
  while (runtime_read_word(input, &entry)) {
    uint64_t fuel = runtime_input_word(input);
    uint64_t argc = runtime_input_word(input);
    if (entry > UINT32_MAX || fuel > INT64_MAX || argc > UINT32_MAX / 32)
      fail("runtime_code_input_header");
    uint64_t env = 1;
    for (uint64_t i = 0; i < argc; ++i) {
      uint64_t words = runtime_input_word(input);
      if (words == 0 || words > UINT32_MAX / 32) fail("runtime_code_input_frame");
      runtime_reserve(words + 1);
      uint64_t value = 1;
      for (uint64_t j = 0; j < words; ++j)
        value = cell(1, 1, value, runtime_input_word(input));
      env = cell(2, 1, value, env);
    }
    seen = 1;
    rc = runtime_value(inst, (uint32_t)entry, (int64_t)fuel, env, 1);
    if (rc) break;
  }
  fclose(input);
  if (!seen) fail("runtime_code_input_empty");
  return rc;
}

static uint64_t fnv1a64(const uint8_t *data, size_t len) {
  uint64_t h = UINT64_C(14695981039346656037);
  for (size_t i = 0; i < len; ++i) {
    h ^= (uint64_t)data[i];
    h *= UINT64_C(1099511628211);
  }
  return h;
}

static const uint64_t CWASM_HDR_MAGIC = UINT64_C(0x575435304357534d); /* WT50CWSM */

static wasmtime_module_t *load_or_compile_module(wasm_engine_t *engine,
                                                 const char *module_path) {
  FILE *f = fopen(module_path, "rb");
  if (!f || fseek(f, 0, SEEK_END)) fail("seed_module");
  long mn = ftell(f);
  if (mn < 0) fail("seed_module");
  rewind(f);
  size_t msize = (size_t)mn;
  uint8_t *mbytes = malloc(msize ? msize : 1);
  if (!mbytes || fread(mbytes, 1, msize, f) != msize) {
    if (f) fclose(f);
    fail("seed_module_read");
  }
  fclose(f);
  uint64_t mhash = fnv1a64(mbytes, msize);

  char cache_path[4096];
  int n = snprintf(cache_path, sizeof cache_path, "%s.cwasm", module_path);
  if (n < 0 || (size_t)n >= sizeof cache_path) fail("seed_path");
  wasmtime_module_t *mod = NULL;
  FILE *cf = fopen(cache_path, "rb");
  if (cf) {
    uint64_t hdr[3] = {0, 0, 0};
    if (fread(hdr, sizeof(uint64_t), 3, cf) == 3 &&
        hdr[0] == CWASM_HDR_MAGIC && hdr[1] == (uint64_t)msize && hdr[2] == mhash &&
        fseek(cf, 0, SEEK_END) == 0) {
      long cn = ftell(cf);
      if (cn >= 24 && fseek(cf, 24, SEEK_SET) == 0) {
        size_t csize = (size_t)(cn - 24);
        uint8_t *cbytes = malloc(csize ? csize : 1);
        if (cbytes && fread(cbytes, 1, csize, cf) == csize) {
          wasmtime_error_t *err = wasmtime_module_deserialize(engine, cbytes, csize, &mod);
          if (err) {
            wasmtime_error_delete(err);
            mod = NULL;
          }
        }
        free(cbytes);
      }
    }
    fclose(cf);
  }
  if (!mod) {
    wasmtime_error_t *err = wasmtime_module_new(engine, mbytes, msize, &mod);
    if (err) {
      free(mbytes);
      wt_fail("seed_module_compile", err, NULL);
    }
    wasm_byte_vec_t ser;
    err = wasmtime_module_serialize(mod, &ser);
    if (!err) {
      char tmp_path[4104];
      snprintf(tmp_path, sizeof tmp_path, "%s.tmp", cache_path);
      FILE *o = fopen(tmp_path, "wb");
      if (o) {
        uint64_t hdr[3] = {CWASM_HDR_MAGIC, (uint64_t)msize, mhash};
        size_t hw = fwrite(hdr, sizeof(uint64_t), 3, o);
        size_t wr = hw == 3 ? fwrite(ser.data, 1, ser.size, o) : 0;
        if (hw == 3 && wr == ser.size && !fclose(o)) (void)rename(tmp_path, cache_path);
        else fclose(o);
      }
      wasm_byte_vec_delete(&ser);
    } else {
      wasmtime_error_delete(err);
    }
  }
  free(mbytes);
  return mod;
}

static uint64_t prepend_words(uint64_t tail, const uint64_t *words, size_t n) {
  uint64_t cur = tail;
  for (size_t i = n; i-- > 0;) cur = cell(1, 1, cur, words[i]);
  return cur;
}

static uint64_t step_i64_list(uint64_t p, uint64_t *word_out) {
  expect_object(p, 257);
  if (word_out) *word_out = read64(p + 16);
  return read64(p + 8);
}

static uint64_t skip_i64_cells(uint64_t p, uint64_t count) {
  for (uint64_t i = 0; i < count; ++i) p = step_i64_list(p, NULL);
  return p;
}

static uint8_t *slurp_file(const char *path, size_t *len_out) {
  FILE *f = fopen(path, "rb");
  if (!f || fseek(f, 0, SEEK_END)) fail("lower_entry_file");
  long n = ftell(f);
  if (n < 0 || n >= (1L << 27)) fail("lower_entry_file_size");
  rewind(f);
  size_t sz = (size_t)n;
  uint8_t *buf = malloc(sz ? sz : 1);
  if (!buf || (sz > 0 && fread(buf, 1, sz, f) != sz)) fail("lower_entry_file_read");
  fclose(f);
  *len_out = sz;
  return buf;
}

static size_t encode_lit_u64(uint64_t v, uint64_t out[16]) {
  size_t n = 0;
  out[n++] = 1;
  do {
    uint64_t d = v & 127;
    v >>= 7;
    if (v) d |= 128;
    out[n++] = d;
  } while (v);
  return n;
}

static uint64_t decode_lit_frame(uint64_t *pp, uint64_t frame_len) {
  if (frame_len < 2 || frame_len > 12) fail("lower_entry_lit_frame");
  uint64_t ltag = 0;
  *pp = step_i64_list(*pp, &ltag);
  if (ltag != 1) fail("lower_entry_lit_tag");
  uint64_t val = 0;
  unsigned shift = 0;
  for (uint64_t i = 1; i < frame_len; ++i) {
    uint64_t d = 0;
    *pp = step_i64_list(*pp, &d);
    if (d > 255) fail("lower_entry_lit_digit");
    uint64_t low = d & 127;
    if (shift == 63 && low > 1) fail("lower_entry_lit_overflow");
    if (shift > 63) fail("lower_entry_lit_overflow");
    val |= low << shift;
    shift += 7;
  }
  return val;
}

static uint64_t encode_packed_bytes(const uint8_t *data, size_t len,
                                    uint64_t packed_mk_ref, uint64_t list_cons_ref,
                                    const uint64_t *nil_words, size_t nil_len) {
  size_t nchunks = (len + 7) / 8;
  runtime_reserve((uint64_t)(nchunks + 4) * 20);
  uint64_t cur = prepend_words(1, nil_words, nil_len);
  uint64_t cur_len = (uint64_t)nil_len;
  for (size_t ci = nchunks; ci-- > 0;) {
    size_t off = ci * 8;
    size_t take = len - off < 8 ? len - off : 8;
    uint64_t w = 0;
    for (size_t k = 0; k < take; ++k) w |= (uint64_t)data[off + k] << (8 * k);
    uint64_t cw[16];
    size_t clen = encode_lit_u64(w, cw);
    cur = cell(1, 1, cur, cur_len);
    cur = prepend_words(cur, cw, clen);
    uint64_t hdr[5] = {2, list_cons_ref, 1, 0, (uint64_t)clen};
    cur = prepend_words(cur, hdr, 5);
    cur_len += 6 + (uint64_t)clen;
  }
  uint64_t blw[16];
  size_t bllen = encode_lit_u64((uint64_t)len, blw);
  cur = cell(1, 1, cur, cur_len);
  cur = prepend_words(cur, blw, bllen);
  uint64_t pbhdr[3] = {2, packed_mk_ref, (uint64_t)bllen};
  cur = prepend_words(cur, pbhdr, 3);
  return cur;
}

static int lower_entry_run(wasmtime_instance_t *inst, uint64_t compile_ns,
                           const char *abi_path, const char *fuel_str,
                           const char *rsx_path, const char *bind_path,
                           const char *out_path) {
  FILE *abi = fopen(abi_path, "rb");
  if (!abi) fail("lower_entry_abi");
  uint64_t root_fn = runtime_input_word(abi);
  uint64_t erase_fuel = runtime_input_word(abi);
  uint64_t packed_mk_ref = runtime_input_word(abi);
  uint64_t list_nil_ref = runtime_input_word(abi);
  uint64_t list_cons_ref = runtime_input_word(abi);
  uint64_t except_ok_ref = runtime_input_word(abi);
  uint64_t except_err_ref = runtime_input_word(abi);
  uint64_t nil_len_u = runtime_input_word(abi);
  if (nil_len_u == 0 || nil_len_u > 32) fail("lower_entry_abi_nil");
  uint64_t nil_words[32];
  for (uint64_t i = 0; i < nil_len_u; ++i) nil_words[i] = runtime_input_word(abi);
  fclose(abi);

  char *endp = NULL;
  unsigned long long eval_fuel_ull = strtoull(fuel_str, &endp, 10);
  if (!fuel_str[0] || (endp && *endp) || eval_fuel_ull > (unsigned long long)INT64_MAX)
    fail("lower_entry_fuel");
  int64_t eval_fuel = (int64_t)eval_fuel_ull;

  size_t rsx_len = 0, bind_len = 0;
  uint8_t *rsx_bytes = slurp_file(rsx_path, &rsx_len);
  uint8_t *bind_bytes = slurp_file(bind_path, &bind_len);

  uint64_t fuel_words[16];
  size_t fuel_wlen = encode_lit_u64(erase_fuel, fuel_words);

  runtime_reserve(64);
  uint64_t val_fuel = prepend_words(1, fuel_words, fuel_wlen);
  uint64_t val_rsx = encode_packed_bytes(rsx_bytes, rsx_len, packed_mk_ref,
                                         list_cons_ref, nil_words, (size_t)nil_len_u);
  uint64_t val_bind = encode_packed_bytes(bind_bytes, bind_len, packed_mk_ref,
                                          list_cons_ref, nil_words, (size_t)nil_len_u);
  free(rsx_bytes);
  free(bind_bytes);

  runtime_reserve(16);
  uint64_t env = 1;
  env = cell(2, 1, val_bind, env);
  env = cell(2, 1, val_rsx, env);
  env = cell(2, 1, val_fuel, env);

  char entry_name[24];
  snprintf(entry_name, sizeof(entry_name), "f%" PRIu64, root_fn);
  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(CTX, inst, entry_name, strlen(entry_name), &item) ||
      item.kind != WASMTIME_EXTERN_FUNC)
    fail("lower_entry_export");
  wasmtime_func_t fn = item.of.func;

  write64(24, cursor);
  write64(32, mem_size);
  write64(40, 0);
  write64(48, 0);
  write64(120, UINT64_MAX);
  write64(128, UINT64_MAX);
  write64(632, cursor - 65536);
  write64(640, cursor - 65536);

  wasmtime_val_t avals[4], rvals[1];
  for (int i = 0; i < 4; ++i) avals[i].kind = WASMTIME_I64;
  avals[0].of.i64 = 24;
  avals[1].of.i64 = INT64_MAX / 4;
  avals[2].of.i64 = eval_fuel;
  avals[3].of.i64 = (int64_t)env;

  uint64_t started = now_ns();
  wasm_trap_t *trap = NULL;
  wasmtime_error_t *err = wasmtime_func_call(CTX, &fn, avals, 4, rvals, 1, &trap);
  if (err) wt_fail("lower_entry_execute", err, NULL);
  if (trap) wt_fail("lower_entry_trap", NULL, trap);
  uint64_t wall_ns = now_ns() - started;

  refresh_mem();
  int64_t tag = rvals[0].of.i64;
  uint64_t status = read64(40), detail = read64(48), present = read64(120);
  printf("runtime=wasmtime-50.0.1 mode=lower-entry entry=%s tag=%" PRId64
         " status=%" PRIu64 " detail=%" PRIu64 " present=%" PRIu64
         " module_load_ms=%" PRIu64 " exec_ms=%" PRIu64 " memory_bytes=%" PRIu64 "\n",
         entry_name, tag, status, detail, present,
         compile_ns / 1000000, wall_ns / 1000000, (uint64_t)mem_size);
  if (tag || status || detail || present > 1) return 1;
  if (!present) {
    puts("lower_refusal=fuel_exhausted");
    return 1;
  }

  uint64_t p = read64(128);
  uint64_t w_tag = 0, w_ctor = 0;
  p = step_i64_list(p, &w_tag);
  p = step_i64_list(p, &w_ctor);
  if (w_tag != 2) fail("lower_entry_result_tag");
  if (w_ctor == except_err_ref) {
    puts("lower_refusal=except_error");
    return 1;
  }
  if (w_ctor != except_ok_ref) fail("lower_entry_result_ctor");

  /* `Except.ok {ε α : Type} (val : α)` carries two `.box` type frames then `[len_val, ...val...]`. */
  for (int param_idx = 0; param_idx < 2; ++param_idx) {
    uint64_t plen = 0;
    p = step_i64_list(p, &plen);
    p = skip_i64_cells(p, plen);
  }
  uint64_t pb_frame_len = 0;
  p = step_i64_list(p, &pb_frame_len);

  uint64_t pb_tag = 0, pb_ref = 0;
  p = step_i64_list(p, &pb_tag);
  p = step_i64_list(p, &pb_ref);
  if (pb_tag != 2 || pb_ref != packed_mk_ref) fail("lower_entry_packed_ctor");

  uint64_t bl_frame_len = 0;
  p = step_i64_list(p, &bl_frame_len);
  uint64_t expected_len = decode_lit_frame(&p, bl_frame_len);
  if (expected_len > (1ULL << 27)) fail("lower_entry_output_size");

  uint64_t chunks_frame_len = 0;
  p = step_i64_list(p, &chunks_frame_len);

  FILE *out = fopen(out_path, "wb");
  if (!out) fail("lower_entry_output");
  uint64_t out_bytes = 0;
  while (1) {
    uint64_t c_tag = 0, c_ref = 0;
    p = step_i64_list(p, &c_tag);
    p = step_i64_list(p, &c_ref);
    if (c_tag != 2) fail("lower_entry_list_tag");
    if (c_ref == list_nil_ref) break;
    if (c_ref != list_cons_ref) fail("lower_entry_list_ctor");
    uint64_t l0 = 0, l1 = 0, l2 = 0;
    p = step_i64_list(p, &l0);
    p = skip_i64_cells(p, l0);
    p = step_i64_list(p, &l1);
    uint64_t w = decode_lit_frame(&p, l1);
    if (out_bytes >= expected_len) fail("lower_entry_extra_chunks");
    uint64_t rem = expected_len - out_bytes;
    size_t take = rem < 8 ? (size_t)rem : 8;
    uint8_t buf[8];
    for (size_t k = 0; k < take; ++k) buf[k] = (uint8_t)((w >> (8 * k)) & 255);
    if (fwrite(buf, 1, take, out) != take) fail("lower_entry_output_write");
    out_bytes += (uint64_t)take;
    p = step_i64_list(p, &l2);
  }
  if (fclose(out) || out_bytes != expected_len) fail("lower_entry_output_close");
  printf("output_bytes=%" PRIu64 "\n", out_bytes);
  return 0;
}

/* The direct route's values are full-width OBJECT-ABI objects. A
 * nullary constructor is immediate. Input cells have a persistent header. */
static uint64_t direct_pair(uint64_t tag, uint64_t fields, uint64_t a, uint64_t b) {
  uint64_t p = cursor;
  if (p > UINT64_MAX - 24) fail("direct_input_memory_size");
  grow_to_pages((p + 24 + 65535) / 65536);
  cursor += 24;
  write64(p, (tag << 56) | (fields << 48));
  write64(p + 8, a);
  write64(p + 16, b);
  return p;
}

static uint64_t direct_nat(uint64_t n) {
  if (n < (UINT64_C(1) << 56)) return 2 * n + 1;
  uint64_t tail = 1;
  for (int shift = 56; shift >= 0; shift -= 8)
    tail = direct_pair(1, 1, tail, (n >> shift) & 255);
  return tail;
}

static uint64_t direct_unbox_nat(uint64_t p) {
  if (p & 1) {
    if ((p >> 1) >= (UINT64_C(1) << 56)) fail("direct_entry_nat_immediate");
    return p >> 1;
  }
  uint64_t n = 0;
  for (unsigned shift = 0; shift < 64; shift += 8) {
    if (!p || read64(p) >> 48 != 257) fail("direct_entry_nat_limb");
    uint64_t byte = read64(p + 16);
    if (byte > 255) fail("direct_entry_nat_digit");
    n |= byte << shift;
    p = read64(p + 8);
    if (p == 1) return n;
  }
  fail("direct_entry_nat_width");
}

static void direct_check_cell(uint64_t p, uint64_t tag, uint64_t fields) {
  if (!p || (p & 1) || read64(p) >> 48 != ((tag << 8) | fields))
    fail("direct_entry_constructor");
}

static void direct_heap_start(wasmtime_instance_t *inst) {
  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(CTX, inst, "__heap_base", 11, &item)) return;
  if (item.kind != WASMTIME_EXTERN_GLOBAL) fail("direct_entry_heap_kind");
  wasmtime_val_t base;
  wasmtime_global_get(CTX, &item.of.global, &base);
  if (base.kind != WASMTIME_I32 && base.kind != WASMTIME_I64)
    fail("direct_entry_heap_kind");
  uint64_t heap = base.kind == WASMTIME_I32 ? (uint32_t)base.of.i32
                                         : (uint64_t)base.of.i64;
  if (heap < 65536 || (heap & 7) || heap > mem_size) fail("direct_entry_heap_boundary");
  cursor = heap;
}

static uint64_t direct_pack(const uint8_t *data, size_t len, uint64_t packed,
                            uint64_t nil, uint64_t cons) {
  uint64_t tail = 2 * nil + 1;
  for (size_t ci = (len + 7) / 8; ci-- > 0;) {
    size_t off = ci * 8;
    size_t take = len - off < 8 ? len - off : 8;
    uint64_t chunk = 0;
    for (size_t k = 0; k < take; ++k) chunk |= (uint64_t)data[off + k] << (8 * k);
    uint64_t value = direct_nat(chunk);
    tail = direct_pair(cons, 2, value, tail);
  }
  return direct_pair(packed, 2, direct_nat((uint64_t)len), tail);
}

static void direct_print_lean_string(uint64_t obj) {
  /* Emitter logical strings are the frontend wire representation: a cons/nil
     list of boxed Unicode scalar values. Entry adapters may wrap Except once. */
  for (unsigned wrap = 0; wrap < 8; ++wrap) {
    if ((obj & 1) || obj > mem_size || mem_size - obj < 24) return;
    uint64_t h = read64(obj), tag = h >> 56, fields = (h >> 48) & 255;
    if (tag == 1 && fields == 2) break;
    if (tag > 244 || fields != 1) return;
    obj = read64(obj + 8);
  }
  for (unsigned depth = 0; depth < 4096; ++depth) {
    if (obj == 1) { putchar('\n'); return; }
    if ((obj & 1) || obj > mem_size || mem_size - obj < 24) return;
    uint64_t h = read64(obj), tag = h >> 56, fields = (h >> 48) & 255;
    if (tag != 1 || fields != 2) return;
    uint64_t c = read64(obj + 8);
    if (!(c & 1) || (c >> 1) >= 0x110000) return;
    uint32_t u = (uint32_t)(c >> 1);
    if (u < 0x80) putchar((int)u);
    else if (u < 0x800) { putchar(0xc0 | (int)(u >> 6)); putchar(0x80 | (int)(u & 63)); }
    else if (u < 0x10000) { putchar(0xe0 | (int)(u >> 12)); putchar(0x80 | (int)((u >> 6) & 63)); putchar(0x80 | (int)(u & 63)); }
    else { putchar(0xf0 | (int)(u >> 18)); putchar(0x80 | (int)((u >> 12) & 63)); putchar(0x80 | (int)((u >> 6) & 63)); putchar(0x80 | (int)(u & 63)); }
    obj = read64(obj + 16);
  }
}

/* Q-FORMAT 1 blob q, matching reports/rsx-lrc/W11Receipt.rsd. */
static void direct_blob_q(const uint8_t *bytes, size_t len, char hex[65]) {
  char header[64];
  int n = snprintf(header, sizeof header, "blob %zu", len);
  if (n < 0 || (size_t)n >= sizeof header || len > SIZE_MAX - (size_t)n - 1)
    fail("[w11_receipt_blob_size]");
  size_t header_len = (size_t)n + 1;
  uint8_t *preimage = malloc(header_len + len);
  if (!preimage) fail("[w11_receipt_blob_allocation]");
  memcpy(preimage, header, header_len);
  memcpy(preimage + header_len, bytes, len);
  seed_sha256(preimage, header_len + len, hex);
  free(preimage);
}

static void verify_direct_receipt(const char *path,
                                  const uint8_t *bundle, size_t bundle_len,
                                  const uint8_t *bindings, size_t bindings_len) {
  static const char header[] = "w11-checked-pair-v1\n";
  static const char algorithm[] = "sha256:";
  enum { header_len = sizeof header - 1, prefix_len = sizeof algorithm - 1,
         line_len = prefix_len + 65, len = header_len + 2 * line_len };
  char receipt[len + 1];
  FILE *f = fopen(path, "rb");
  if (!f) fail("[w11_receipt_missing]");
  size_t got = fread(receipt, 1, sizeof receipt, f);
  int failed = ferror(f);
  fclose(f);
  if (failed || got != len || memcmp(receipt, header, header_len))
    fail("[w11_receipt_format]");
  for (size_t start = header_len; start < len; start += line_len) {
    if (memcmp(receipt + start, algorithm, prefix_len)) fail("[w11_receipt_format]");
    for (size_t i = prefix_len; i < line_len - 1; ++i) {
      char c = receipt[start + i];
      if (!(('0' <= c && c <= '9') || ('a' <= c && c <= 'f')))
        fail("[w11_receipt_format]");
    }
    if (receipt[start + line_len - 1] != '\n') fail("[w11_receipt_format]");
  }
  char observed[65];
  direct_blob_q(bundle, bundle_len, observed);
  if (memcmp(receipt + header_len + prefix_len, observed, 64)) fail("[w11_bundle_q]");
  direct_blob_q(bindings, bindings_len, observed);
  if (memcmp(receipt + header_len + line_len + prefix_len, observed, 64)) fail("[w11_bindings_q]");
}

static int direct_entry_run(wasmtime_instance_t *inst, uint64_t load_ns,
                            const char *abi_path, const char *fuel_str,
                            const char *rsx_path, const char *bind_path,
                            const char *out_path, const char *receipt_path) {
  FILE *abi = fopen(abi_path, "rb");
  if (!abi) fail("direct_entry_abi");
  uint64_t erase_fuel = runtime_input_word(abi);
  uint64_t packed = runtime_input_word(abi), nil = runtime_input_word(abi);
  uint64_t cons = runtime_input_word(abi), ok = runtime_input_word(abi);
  uint64_t error = runtime_input_word(abi), extra;
  if (erase_fuel >= (UINT64_C(1) << 56) || packed >= 244 || nil >= 244 ||
      cons >= 244 || ok >= 244 || error >= 244 || cons == nil || ok == error ||
      runtime_read_word(abi, &extra)) fail("direct_entry_abi_layout");
  fclose(abi);

  char *end = NULL;
  uint64_t fuel = strtoull(fuel_str, &end, 10);
  if (!fuel_str[0] || *end || fuel > INT64_MAX) fail("direct_entry_fuel");
  size_t rsx_len = 0, bind_len = 0;
  uint8_t *rsx_bytes = slurp_file(rsx_path, &rsx_len);
  uint8_t *bind_bytes = slurp_file(bind_path, &bind_len);
  verify_direct_receipt(receipt_path, rsx_bytes, rsx_len, bind_bytes, bind_len);
  direct_heap_start(inst);
  uint64_t rsx = direct_pack(rsx_bytes, rsx_len, packed, nil, cons);
  uint64_t bindings = direct_pack(bind_bytes, bind_len, packed, nil, cons);
  free(rsx_bytes);
  free(bind_bytes);

  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(CTX, inst, "f0", 2, &item) ||
      item.kind != WASMTIME_EXTERN_FUNC) fail("direct_entry_export");
  write64(24, cursor);
  write64(32, mem_size);
  write64(40, 0);
  write64(48, 0);
  write64(120, UINT64_MAX);
  wasmtime_val_t args[] = {
    {.kind = WASMTIME_I64, .of.i64 = 24},
    {.kind = WASMTIME_I64, .of.i64 = (int64_t)fuel},
    {.kind = WASMTIME_I64, .of.i64 = (int64_t)direct_nat(erase_fuel)},
    {.kind = WASMTIME_I64, .of.i64 = (int64_t)rsx},
    {.kind = WASMTIME_I64, .of.i64 = (int64_t)bindings},
  }, ret;
  wasm_trap_t *trap = NULL;
  uint64_t start = now_ns();
  wasmtime_error_t *err = wasmtime_func_call(CTX, &item.of.func, args, 5, &ret, 1, &trap);
  uint64_t elapsed = now_ns() - start;
  if (err || trap) wt_fail("direct_entry_execute", err, trap);
  refresh_mem();
  if (ret.kind != WASMTIME_I64) fail("direct_entry_result_kind");
  uint64_t tag = (uint64_t)ret.of.i64, status = read64(40), detail = read64(48);
  printf("direct_entry tag=%" PRIu64 " status=%" PRIu64 " detail=%" PRIu64
         " module_load_ns=%" PRIu64 " exec_ns=%" PRIu64 " memory_bytes=%zu\n",
         tag, status, detail, load_ns, elapsed, mem_size);
  if (tag || status || detail) return 1;
  uint64_t result = read64(120);
  if (result && !(result & 1) && read64(result) >> 48 == ((error << 8) | 1)) {
    puts("lower_refusal=except_error");
    printf("lower_refusal_text=");
    direct_print_lean_string(read64(result + 8));
    return 1;
  }
  direct_check_cell(result, ok, 1);
  uint64_t obj = read64(result + 8);
  direct_check_cell(obj, packed, 2);
  uint64_t len = direct_unbox_nat(read64(obj + 8));
  if (len > (1ULL << 27)) fail("direct_entry_output_size");
  uint64_t cur = read64(obj + 16);
  uint8_t *data = malloc(len ? (size_t)len : 1);
  if (!data) fail("direct_entry_output_alloc");
  for (uint64_t off = 0; off < len; off += 8) {
    direct_check_cell(cur, cons, 2);
    uint64_t chunk = direct_unbox_nat(read64(cur + 8));
    size_t take = len - off < 8 ? (size_t)(len - off) : 8;
    for (size_t k = 0; k < take; ++k) data[off + k] = (uint8_t)(chunk >> (8 * k));
    if (take < 8 && (chunk >> (8 * take))) fail("direct_entry_output_padding");
    cur = read64(cur + 16);
  }
  if (cur != 2 * nil + 1) fail("direct_entry_output_tail");
  FILE *out = fopen(out_path, "wb");
  if (!out || fwrite(data, 1, (size_t)len, out) != len || fclose(out))
    fail("direct_entry_output_write");
  free(data);
  printf("output_bytes=%" PRIu64 "\n", len);
  return 0;
}

static int direct_smoke(wasmtime_instance_t *inst, uint64_t load_ns) {
  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(CTX, inst, "f0", 2, &item) ||
      item.kind != WASMTIME_EXTERN_FUNC) fail("direct_probe_export");
  direct_heap_start(inst);
  write64(24, cursor);
  write64(32, mem_size);
  const uint64_t fuel[] = {64, 1, 0};
  for (unsigned i = 0; i < sizeof(fuel) / sizeof(fuel[0]); ++i) {
    write64(40, 0);
    write64(48, 0);
    write64(120, UINT64_MAX);
    wasmtime_val_t args[] = {
      {.kind = WASMTIME_I64, .of.i64 = 24},
      {.kind = WASMTIME_I64, .of.i64 = (int64_t)fuel[i]},
      {.kind = WASMTIME_I64, .of.i64 = 85},
    }, ret;
    wasm_trap_t *trap = NULL;
    uint64_t start = now_ns();
    wasmtime_error_t *err = wasmtime_func_call(CTX, &item.of.func, args, 3, &ret, 1, &trap);
    uint64_t elapsed = now_ns() - start;
    if (err || trap) wt_fail("direct_probe_call", err, trap);
    refresh_mem();
    if (ret.kind != WASMTIME_I64) fail("direct_probe_result_kind");
    uint64_t tag = (uint64_t)ret.of.i64;
    uint64_t status = read64(40), detail = read64(48), value = read64(120);
    printf("fuel=%" PRIu64 " tag=%" PRIu64 " status=%" PRIu64
           " detail=%" PRIu64 " out_word=%" PRIu64 " exec_ns=%" PRIu64 "\n",
           fuel[i], tag, status, detail, value, elapsed);
    if (i == 0 && (tag || status || detail || value != 85)) fail("direct_probe_value");
    if (i > 0 && (tag != 2 || status != 2 || detail != (UINT64_C(2) << 56) ||
                  value != UINT64_MAX))
      fail("direct_probe_fuel");
  }
  printf("direct_probe module_load_ns=%" PRIu64 " memory_bytes=%zu\n", load_ns, mem_size);
  return 0;
}

/* Print the object ABI's Nat in hexadecimal, including outputs wider than i64. */
static void direct_print_nat(uint64_t value) {
  if (value & 1) {
    printf("%" PRIx64 "\n", direct_unbox_nat(value));
    return;
  }
  uint8_t digits[64];
  size_t count = 0;
  for (; value != 1; value = read64(value + 8)) {
    if (count == sizeof(digits)) fail("direct_values_nat_width");
    direct_check_cell(value, 1, 1);
    uint64_t digit = read64(value + 16);
    if (digit > 255) fail("direct_values_nat_digit");
    digits[count++] = (uint8_t)digit;
  }
  while (count > 1 && digits[count - 1] == 0) --count;
  printf("%x", (unsigned)digits[--count]);
  while (count) printf("%02x", (unsigned)digits[--count]);
  putchar('\n');
}

/* Direct roots may return the logical String.mk (List Char) representation.
 * A Char is an immediate Unicode scalar. Write its UTF-8 bytes without adding
 * a newline: the program determines its own final byte. */
static void direct_put_byte(int byte, int hex) {
  if ((hex ? printf("%02x", (unsigned)byte) : putchar(byte)) < 0)
    fail("direct_values_string_write");
}

static void direct_print_char(uint64_t value, int hex) {
  if (!(value & 1)) fail("direct_values_char_repr");
  uint64_t c = value >> 1;
  if (c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff))
    fail("direct_values_char_scalar");
  if (c < 0x80) {
    direct_put_byte((int)c, hex);
  } else if (c < 0x800) {
    direct_put_byte((int)(0xc0 | (c >> 6)), hex);
    direct_put_byte((int)(0x80 | (c & 0x3f)), hex);
  } else if (c < 0x10000) {
    direct_put_byte((int)(0xe0 | (c >> 12)), hex);
    direct_put_byte((int)(0x80 | ((c >> 6) & 0x3f)), hex);
    direct_put_byte((int)(0x80 | (c & 0x3f)), hex);
  } else {
    direct_put_byte((int)(0xf0 | (c >> 18)), hex);
    direct_put_byte((int)(0x80 | ((c >> 12) & 0x3f)), hex);
    direct_put_byte((int)(0x80 | ((c >> 6) & 0x3f)), hex);
    direct_put_byte((int)(0x80 | (c & 0x3f)), hex);
  }
}

static void direct_print_string(uint64_t value, int hex) {
  if (!value || (value & 1)) fail("direct_values_string_repr");
  uint64_t kind = read64(value) >> 48;
  if (kind == 1) {
    direct_check_cell(value, 0, 1);
    uint64_t list = read64(value + 8);
    /* Lean 4.36: a String is `String.ofByteArray` over its UTF-8 bytes, one flat byte cell (lib/rt/SArray.rsd:
       tag 248, size at +8, capacity at +16, bytes from +24). Lean 4.14's `String.mk` holds a list of Chars. */
    if (list && !(list & 1) && list <= mem_size && 24 <= mem_size - list && read64(list) >> 56 == 248) {
      uint64_t size = read64(list + 8);
      if (size > read64(list + 16) || size > mem_size - list - 24) fail("direct_values_string_size");
      for (uint64_t i = 0; i < size; ++i) direct_put_byte(mem_data[list + 24 + i], hex);
      return;
    }
    uint64_t count = 0;
    while (list != 1) {
      if (++count > mem_size / 24) fail("direct_values_string_cycle");
      direct_check_cell(list, 1, 2);
      direct_print_char(read64(list + 8), hex);
      list = read64(list + 16);
    }
    return;
  }
  /* Extern String roots use the runtime object's NUL-inclusive byte count. */
  direct_check_cell(value, 249, 0);
  uint64_t size = read64(value + 8);
  uint64_t capacity = read64(value + 16);
  if (!size || size > capacity || value > mem_size ||
      32 > mem_size - value || size > mem_size - value - 32)
    fail("direct_values_string_size");
  if (mem_data[value + 32 + size - 1] != 0)
    fail("direct_values_string_terminator");
  if (hex) {
    for (uint64_t i = 0; i < size - 1; ++i)
      direct_put_byte(mem_data[value + 32 + i], 1);
  } else if (fwrite(mem_data + value + 32, 1, (size_t)(size - 1), stdout) != size - 1) {
    fail("direct_values_string_write");
  }
}

/* The decimal stream and the raw file supply identical persistent cells.
   Both callers check size and arithmetic overflow before allocation. */
static uint64_t direct_alloc_byte_array(uint64_t size) {
  uint64_t value = cursor;
  cursor += 24 + ((size + 7) & ~UINT64_C(7));
  grow_to_pages((cursor + 65535) / 65536);
  /* lib/rt/SArray.rsd uses tag 248 and one-byte elements. The host input
     has persistent ownership and its length equals its capacity. */
  write64(value, (UINT64_C(248) << 56) | (UINT64_C(1) << 48));
  write64(value + 8, size);
  write64(value + 16, size);
  return value;
}

static uint64_t direct_byte_array(FILE *input) {
  uint64_t size = runtime_input_word(input);
  if (size > UINT32_MAX - 32 || cursor > UINT64_MAX - size - 65566)
    fail("direct_values_byte_array_size");
  uint64_t value = direct_alloc_byte_array(size);
  for (uint64_t i = 0; i < size; ++i) {
    uint64_t byte = runtime_input_word(input);
    if (byte > UINT8_MAX) fail("direct_values_byte_array_element");
    mem_data[value + 24 + i] = (uint8_t)byte;
  }
  return value;
}

/* Ingest one regular file directly as the same persistent ByteArray that
 * direct-byte-option-string constructs. No text parsing, rewriting, or verdict
 * path is implemented by this adapter. */
static uint64_t direct_raw_byte_array(FILE *input) {
  struct stat st;
  if (fstat(fileno(input), &st) || !S_ISREG(st.st_mode) || st.st_size < 0)
    fail("direct_raw_file");
  uint64_t size = (uint64_t)st.st_size;
  wasm_memorytype_t *ty = wasmtime_memory_type(CTX, &MEM);
  if (!ty) fail("direct_raw_memory_type");
  int wide = wasmtime_memorytype_is64(ty);
  wasm_memorytype_delete(ty);
  uint64_t limit = wide ? (UINT64_C(16) << 30) : (UINT64_C(1) << 32);
  if (size > SIZE_MAX || size > limit - 24 || cursor > limit - 24 - size ||
      (cursor & 7) || (!wide && size > UINT32_MAX - 32))
    fail("direct_raw_size");
  uint64_t value = direct_alloc_byte_array(size);
  if (fread(mem_data + value + 24, 1, (size_t)size, input) != size ||
      fgetc(input) != EOF || ferror(input))
    fail("direct_raw_read");
  return value;
}

static uint64_t direct_call(const wasmtime_func_t *fn, wasmtime_val_t *args,
                            size_t argc, const char *where, const char *refusal) {
  write64(24, cursor);
  write64(32, mem_size);
  write64(40, 0);
  write64(48, 0);
  write64(120, UINT64_MAX);
  /* Clear the allocator slab table and free-list heads between requests. */
  for (uint64_t off = 344; off <= 632; off += 8) write64(24 + off, 0);
  wasm_trap_t *trap = NULL;
  wasmtime_val_t ret;
  wasmtime_error_t *err = wasmtime_func_call(CTX, fn, args, argc, &ret, 1, &trap);
  if (err || trap) wt_fail(where, err, trap);
  refresh_mem();
  if (ret.kind != WASMTIME_I64 || ret.of.i64 || read64(40) || read64(48)) {
    fprintf(stderr, "runtime status=%" PRIu64 " detail=%" PRIu64 "\n", read64(40), read64(48));
    fail(refusal);
  }
  return read64(120);
}

/* Read a decimal Nat up to 64 base-256 digits (matching direct_print_nat),
 * staying in a 64-bit register for inputs < 2^64. */
static uint64_t direct_input_nat(FILE *input) {
  int ch;
  do {
    ch = getc_unlocked(input);
    if (ch == EOF) {
      if (ferror(input)) fail("runtime_code_input_read");
      fail("runtime_code_input_truncated");
    }
  } while (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '\f' || ch == '\v');
  if (ch < '0' || ch > '9') fail("runtime_code_input_word");
  uint64_t value = 0;
  for (;;) {
    unsigned digit = (unsigned)(ch - '0');
    if (value > (UINT64_MAX - digit) / 10) break;
    value = 10 * value + digit;
    ch = getc_unlocked(input);
    if (ch == EOF) {
      if (ferror(input)) fail("runtime_code_input_read");
      return direct_nat(value);
    }
    if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '\f' || ch == '\v')
      return direct_nat(value);
    if (ch < '0' || ch > '9') fail("runtime_code_input_word");
  }
  uint8_t digits[64];
  size_t len = 0;
  for (uint64_t v = value; v; v >>= 8) digits[len++] = (uint8_t)(v & 255u);
  for (;;) {
    unsigned carry = (unsigned)(ch - '0');
    for (size_t i = 0; i < len; ++i) {
      unsigned w = 10u * (unsigned)digits[i] + carry;
      digits[i] = (uint8_t)(w & 255u);
      carry = w >> 8;
    }
    if (carry) {
      if (len == sizeof(digits)) fail("direct_values_nat_width");
      digits[len++] = (uint8_t)carry;
    }
    ch = getc_unlocked(input);
    if (ch == EOF) {
      if (ferror(input)) fail("runtime_code_input_read");
      break;
    }
    if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '\f' || ch == '\v')
      break;
    if (ch < '0' || ch > '9') fail("runtime_code_input_word");
  }
  uint64_t tail = 1;
  for (size_t i = len; i-- > 0;)
    tail = direct_pair(1, 1, tail, digits[i]);
  return tail;
}

static int direct_values(wasmtime_instance_t *inst, const char *request_path,
                         int string_result, const char *option_abi, int raw) {
  uint64_t none_tag = 0, some_tag = 0;
  if (option_abi) {
    FILE *abi = fopen(option_abi, "rb");
    if (!abi) fail("direct_values_option_abi");
    none_tag = runtime_input_word(abi);
    some_tag = runtime_input_word(abi);
    uint64_t extra;
    if (none_tag > 244 || some_tag > 244 || runtime_read_word(abi, &extra))
      fail("direct_values_option_abi");
    fclose(abi);
  }
  FILE *input = fopen(request_path, "rb");
  if (!input) fail("direct_values_input");
  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(CTX, inst, "f0", 2, &item) ||
      item.kind != WASMTIME_EXTERN_FUNC) fail("direct_values_export");
  uint64_t arity;
  while (raw || runtime_read_word(input, &arity)) {
    if (raw) arity = 1;
    wasmtime_val_t args[10] = {{.kind = WASMTIME_I64, .of.i64 = 24}};
    if ((option_abi && arity != 1) || arity > 8) fail("direct_values_arity");
    /* The file mode has the same reduction budget as the Arena decimal request. */
    uint64_t fuel = raw ? UINT64_C(4611686018427387904) : runtime_input_word(input);
    if (fuel > INT64_MAX) fail("direct_values_fuel");
    args[1] = (wasmtime_val_t){.kind = WASMTIME_I64, .of.i64 = (int64_t)fuel};
    for (size_t i = 0; i < arity; ++i) {
      uint64_t arg = raw ? direct_raw_byte_array(input) :
                     option_abi ? direct_byte_array(input) : direct_input_nat(input);
      args[2 + i] = (wasmtime_val_t){.kind = WASMTIME_I64,
        .of.i64 = (int64_t)arg};
    }
    uint64_t value = direct_call(&item.of.func, args, 2 + arity,
                                 "direct_values_call", "direct_values_refusal");
    if (option_abi) {
      if (value == 2 * none_tag + 1) {
        puts("none\t-");
      } else {
        direct_check_cell(value, some_tag, 1);
        fputs("some\t", stdout);
        direct_print_string(read64(value + 8), 1);
        putchar('\n');
      }
    } else if (string_result) direct_print_string(value, 0);
    else direct_print_nat(value);
    if (raw) break;
  }
  fclose(input);
  return 0;
}

/* The ranked observation uses the checked image's List and Except tags.
 * Input, Ground, Source and Row are single-constructor products. */
typedef struct {
  uint64_t nil, cons, ok, error;
} ranked_abi_t;

static uint64_t ranked_read_length(FILE *input) {
  uint64_t length = runtime_input_word(input);
  if (length > (UINT64_C(1) << 20)) fail("direct_ranked_input_length");
  return length;
}

static uint64_t ranked_alloc(uint64_t tag, uint64_t fields, uint64_t payload) {
  if (cursor > UINT32_MAX - payload - 65566) fail("direct_ranked_input_memory");
  uint64_t value = cursor + 8;
  cursor += 16 + ((payload + 7) & ~UINT64_C(7));
  grow_to_pages((cursor + 65535) / 65536);
  write64(value - 8, 0);
  write64(value, (tag << 56) | (fields << 48));
  return value;
}

typedef uint64_t (*ranked_read_item)(FILE *, const ranked_abi_t *);

static uint64_t ranked_read_list(FILE *input, const ranked_abi_t *abi, ranked_read_item read_item) {
  uint64_t size = ranked_read_length(input);
  uint64_t head = 2 * abi->nil + 1;
  uint64_t tail = 0;
  for (uint64_t i = 0; i < size; ++i) {
    uint64_t item = read_item(input, abi);
    uint64_t next = ranked_alloc(abi->cons, 2, 16);
    write64(next + 8, item);
    write64(next + 16, 2 * abi->nil + 1);
    if (tail) write64(tail + 16, next);
    else head = next;
    tail = next;
  }
  return head;
}

static uint64_t ranked_read_char(FILE *input, const ranked_abi_t *abi) {
  (void)abi;
  uint64_t scalar = runtime_input_word(input);
  if (scalar > 0x10ffff || (scalar >= 0xd800 && scalar <= 0xdfff))
    fail("direct_ranked_input_scalar");
  return 2 * scalar + 1;
}

/* W11 selects the logical String.mk (List Char) carrier for String.hash
 * and the comparison bodies in this cone. */
static uint64_t ranked_read_name(FILE *input, const ranked_abi_t *abi) {
  uint64_t chars = ranked_read_list(input, abi, ranked_read_char);
  uint64_t value = ranked_alloc(0, 1, 8);
  write64(value + 8, chars);
  return value;
}

static uint64_t ranked_read_names(FILE *input, const ranked_abi_t *abi) {
  uint64_t size = ranked_read_length(input);
  uint64_t value = ranked_alloc(246, 0, 16 + 8 * size);
  write64(value + 8, size);
  write64(value + 16, size);
  for (uint64_t i = 0; i < size; ++i)
    write64(value + 24 + 8 * i, ranked_read_name(input, abi));
  return value;
}

static uint64_t ranked_read_ground(FILE *input, const ranked_abi_t *abi) {
  uint64_t ground = ranked_alloc(0, 3, 24);
  write64(ground + 8, ranked_read_name(input, abi));
  write64(ground + 16, ranked_read_list(input, abi, ranked_read_name));
  uint64_t source = ranked_alloc(0, 3, 24);
  write64(source + 8, ranked_read_name(input, abi));
  write64(source + 16, direct_nat(runtime_input_word(input)));
  write64(source + 24, ranked_read_name(input, abi));
  write64(ground + 24, source);
  return ground;
}

static void ranked_print_string(uint64_t value) {
  fputs(" s", stdout);
  direct_print_string(value, 1);
}

static void ranked_print_list(uint64_t value, const ranked_abi_t *abi) {
  uint64_t nil = 2 * abi->nil + 1;
  uint64_t size = 0;
  for (uint64_t p = value; p != nil; p = read64(p + 16)) {
    if (++size > mem_size / 24) fail("direct_ranked_list_cycle");
    direct_check_cell(p, abi->cons, 2);
  }
  printf(" %" PRIu64, size);
  for (uint64_t p = value; p != nil; p = read64(p + 16))
    ranked_print_string(read64(p + 8));
}

static void ranked_print_result(uint64_t value, const ranked_abi_t *abi) {
  if (value && !(value & 1) && read64(value) >> 56 == abi->error) {
    direct_check_cell(value, abi->error, 1);
    fputs("error", stdout);
    ranked_print_string(read64(value + 8));
    putchar('\n');
    return;
  }
  direct_check_cell(value, abi->ok, 1);
  uint64_t array = read64(value + 8);
  direct_check_cell(array, 246, 0);
  uint64_t size = read64(array + 8);
  uint64_t capacity = read64(array + 16);
  if (size > capacity || 24 > mem_size - array || capacity > (mem_size - array - 24) / 8)
    fail("direct_ranked_output_array");
  printf("ok %" PRIu64, size);
  for (uint64_t i = 0; i < size; ++i) {
    uint64_t row = read64(array + 24 + i * 8);
    direct_check_cell(row, 0, 4);
    ranked_print_string(read64(row + 8));
    printf(" %" PRIu64, direct_unbox_nat(read64(row + 16)));
    uint64_t source = read64(row + 24);
    if (source == 1) fputs(" 0", stdout); /* Option.none */
    else {
      direct_check_cell(source, 1, 1); /* Option.some */
      source = read64(source + 8);
      direct_check_cell(source, 0, 3);
      fputs(" 1", stdout);
      ranked_print_string(read64(source + 8));
      printf(" %" PRIu64, direct_unbox_nat(read64(source + 16)));
      ranked_print_string(read64(source + 24));
    }
    ranked_print_list(read64(row + 32), abi);
  }
  if (putchar('\n') == EOF) fail("direct_ranked_output");
}

static int direct_ranked(wasmtime_instance_t *inst, const char *requests, const char *layout) {
  FILE *abi_file = fopen(layout, "rb");
  if (!abi_file) fail("direct_ranked_abi");
  ranked_abi_t abi;
  abi.nil = runtime_input_word(abi_file);
  abi.cons = runtime_input_word(abi_file);
  abi.ok = runtime_input_word(abi_file);
  abi.error = runtime_input_word(abi_file);
  uint64_t extra;
  if (abi.nil > 244 || abi.cons > 244 || abi.ok > 244 || abi.error > 244 ||
      abi.nil == abi.cons || abi.ok == abi.error || runtime_read_word(abi_file, &extra))
    fail("direct_ranked_abi");
  fclose(abi_file);
  FILE *input = fopen(requests, "rb");
  if (!input) fail("direct_ranked_input");
  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(CTX, inst, "f0", 2, &item) ||
      item.kind != WASMTIME_EXTERN_FUNC) fail("direct_ranked_export");
  uint64_t arena = cursor;
  uint64_t fuel;
  while (runtime_read_word(input, &fuel)) {
    if (fuel > INT64_MAX) fail("direct_ranked_fuel");
    cursor = arena;
    uint64_t value = ranked_alloc(0, 3, 24);
    write64(value + 8, ranked_read_names(input, &abi));
    write64(value + 16, ranked_read_list(input, &abi, ranked_read_name));
    write64(value + 24, ranked_read_list(input, &abi, ranked_read_ground));
    wasmtime_val_t args[3] = {
      {.kind = WASMTIME_I64, .of.i64 = 24},
      {.kind = WASMTIME_I64, .of.i64 = (int64_t)fuel},
      {.kind = WASMTIME_I64, .of.i64 = (int64_t)value},
    };
    ranked_print_result(direct_call(&item.of.func, args, 3,
                                      "direct_ranked_call", "direct_ranked_refusal"), &abi);
  }
  fclose(input);
  return 0;
}

static size_t host_pstack_bytes = (size_t)1536 * 1024 * 1024;

static void *worker(void *unused) {
  (void)unused;
  int named_backend = host_argc == 6 && !strcmp(host_argv[1], "rsc-entry");
  int run_code_rows = host_argc == 4 && !strcmp(host_argv[1], "runtime-code-rows");
  int run_lower_entry = host_argc == 8 && !strcmp(host_argv[1], "lower-entry");
  int direct_smoke_mode = host_argc == 3 && !strcmp(host_argv[1], "direct-smoke");
  int run_direct_values = host_argc == 4 && !strcmp(host_argv[1], "direct-values");
  int run_direct_strings = host_argc == 4 && !strcmp(host_argv[1], "direct-values-string");
  int raw = host_argc == 5 && !strcmp(host_argv[1], "direct-raw-option-string");
  int run_direct_byte_options = raw || (host_argc == 5 && !strcmp(host_argv[1], "direct-byte-option-string"));
  int run_direct_ranked = host_argc == 5 && !strcmp(host_argv[1], "direct-ranked");
  int run_direct_entry = host_argc >= 2 && !strcmp(host_argv[1], "direct-entry");
  if (run_direct_entry && (host_argc != 10 || strcmp(host_argv[8], "--checked-receipt")))
    fail("[w11_receipt_missing]");
  if (!named_backend && !run_code_rows && !run_lower_entry &&
      !direct_smoke_mode && !run_direct_values && !run_direct_strings && !run_direct_byte_options &&
      !run_direct_ranked && !run_direct_entry)
    fail("usage: SeedWasmtime rsc-entry TRANSLATED_EXECUTOR INPUT OUTPUT ENTRY | runtime-code-rows TRANSLATED_WASM REQUESTS | lower-entry TRANSLATED_L1 ABI_CFG FUEL RSX BINDINGS OUTPUT | direct-smoke TRANSLATED_WASM | direct-values TRANSLATED_WASM REQUESTS | direct-values-string TRANSLATED_WASM REQUESTS | direct-byte-option-string TRANSLATED_WASM REQUESTS OPTION_ABI | direct-raw-option-string TRANSLATED_WASM FILE OPTION_ABI | direct-ranked TRANSLATED_WASM REQUESTS RANKED_ABI | direct-entry TRANSLATED_L1 ABI_CFG FUEL RSX BINDINGS OUTPUT --checked-receipt RECEIPT");

  uint16_t endian = 1;
  if (*(uint8_t *)&endian != 1) fail("seed_host_endianness");

  const char *module_path = host_argv[2];
  wasm_config_t *cfg = wasm_config_new();
  wasmtime_config_wasm_exceptions_set(cfg, true);
  wasmtime_config_wasm_memory64_set(cfg, true);
  /* Reserve virtual address space once. Moving the memory after ingesting a
     multi-GiB ByteArray can make two copies resident at the first growth. */
  if (raw) wasmtime_config_memory_reservation_set(cfg, UINT64_C(16) << 30);
  wasmtime_config_parallel_compilation_set(cfg, false);
  size_t wasm_stack = host_pstack_bytes > (size_t)256 * 1024 * 1024
                        ? host_pstack_bytes - (size_t)256 * 1024 * 1024
                        : (size_t)512 * 1024 * 1024;
  wasmtime_config_max_wasm_stack_set(cfg, wasm_stack);
  wasmtime_config_async_stack_size_set(cfg, wasm_stack + (size_t)128 * 1024 * 1024);
  wasm_engine_t *engine = wasm_engine_new_with_config(cfg);
  if (!engine) fail("seed_engine");
  wasmtime_store_t *store = wasmtime_store_new(engine, NULL, NULL);
  CTX = wasmtime_store_context(store);

  uint64_t compile_start = now_ns();
  wasmtime_module_t *mod = load_or_compile_module(engine, module_path);
  uint64_t compile_ns = now_ns() - compile_start;

  wasmtime_instance_t inst;
  wasm_trap_t *trap = NULL;
  wasmtime_error_t *err = wasmtime_instance_new(CTX, mod, NULL, 0, &inst, &trap);
  if (err) wt_fail("seed_instantiate", err, NULL);
  if (trap) wt_fail("seed_wasm_trap", NULL, trap);

  wasmtime_extern_t item;
  if (!wasmtime_instance_export_get(CTX, &inst, "memory", 6, &item) ||
      item.kind != WASMTIME_EXTERN_MEMORY)
    fail("seed_export_memory");
  MEM = item.of.memory;
  refresh_mem();

  if ((run_lower_entry || run_direct_entry || run_direct_values || run_direct_strings ||
       run_direct_byte_options || run_direct_ranked) && mem_size > cursor) {
    /* The instance has already placed its static objects in this memory.
     * Pack host inputs in newly grown pages so those objects survive. */
    cursor = (uint64_t)mem_size;
  }

  if (direct_smoke_mode || run_direct_values || run_direct_strings ||
      run_direct_byte_options || run_direct_ranked) {
    if (direct_smoke_mode) host_rc = direct_smoke(&inst, compile_ns);
    else if (run_direct_ranked) host_rc = direct_ranked(&inst, host_argv[3], host_argv[4]);
    else host_rc = direct_values(&inst, host_argv[3], run_direct_strings,
                                run_direct_byte_options ? host_argv[4] : NULL, raw);
    wasmtime_module_delete(mod);
    wasmtime_store_delete(store);
    wasm_engine_delete(engine);
    return NULL;
  }
  if (run_code_rows) {
    uint64_t exec_start = now_ns();
    int rc = runtime_code_rows(&inst, host_argv[3]);
    uint64_t exec_ns = now_ns() - exec_start;
    fprintf(stderr,
            "{\"mode\":\"runtime-code-rows\",\"module_load_ns\":\"%" PRIu64
            "\",\"exec_ns\":\"%" PRIu64 "\",\"memory_bytes\":%" PRIu64 "}\n",
            compile_ns, exec_ns, (uint64_t)mem_size);
    wasmtime_module_delete(mod);
    wasmtime_store_delete(store);
    wasm_engine_delete(engine);
    host_rc = rc;
    return NULL;
  }

  if (run_lower_entry || run_direct_entry) {
    int rc = run_direct_entry
      ? direct_entry_run(&inst, compile_ns, host_argv[3], host_argv[4],
                         host_argv[5], host_argv[6], host_argv[7], host_argv[9])
      : lower_entry_run(&inst, compile_ns, host_argv[3], host_argv[4],
                        host_argv[5], host_argv[6], host_argv[7]);
    wasmtime_module_delete(mod);
    wasmtime_store_delete(store);
    wasm_engine_delete(engine);
    host_rc = rc;
    return NULL;
  }

  FILE *input = fopen(host_argv[3], "rb");
  if (!input || fseek(input, 0, SEEK_END)) fail("seed_input");
  long length = ftell(input);
  if (length < 0 || length >= (1L << 26)) fail("seed_input_size");
  rewind(input);
  uint8_t *bytes = malloc((size_t)length + 1);
  if (!bytes || fread(bytes, 1, (size_t)length, input) != (size_t)length)
    fail("seed_input_read");
  fclose(input);

  uint64_t pages = (65536 + 32 * ((uint64_t)length + 520) + 65535) / 65536;
  grow_to_pages(pages);

  uint64_t literals[256];
  for (unsigned b = 0; b < 256; ++b) {
    uint64_t digits = b ? cell(1, 1, 1, b) : 1;
    literals[b] = cell(1, 0, digits, 0);
  }
  /* Back-end configuration word as LE base-256 magnitude. */
  uint64_t mode = compiler_mode_word();
  uint64_t head = 1;
  for (long i = length; i-- > 0;) head = cell(2, 1, literals[bytes[i]], head);
  free(bytes);

  write64(24, cursor);
  write64(32, mem_size);
  write64(632, cursor - 65536);
  write64(640, cursor - 65536);

  const char *entry = host_argv[5];
  if (!wasmtime_instance_export_get(CTX, &inst, entry, strlen(entry), &item) ||
      item.kind != WASMTIME_EXTERN_FUNC)
    fail("seed_export_entry");
  wasmtime_func_t fn = item.of.func;

  wasmtime_val_t avals[6], rvals[1];
  for (int i = 0; i < 6; ++i) avals[i].kind = WASMTIME_I64;
  avals[0].of.i64 = 24;
  avals[1].of.i64 = INT64_C(1000000000);
  avals[2].of.i64 = 0;
  avals[3].of.i64 = (int64_t)mode;
  avals[4].of.i64 = (int64_t)head;
  avals[5].of.i64 = 0;

  uint64_t started = now_ns();
  trap = NULL;
  err = wasmtime_func_call(CTX, &fn, avals, 6, rvals, 1, &trap);
  if (err) wt_fail("seed_execute", err, NULL);
  if (trap) wt_fail("seed_execute_trap", NULL, trap);
  uint64_t wall_ns = now_ns() - started;

  refresh_mem();
  int64_t tag = rvals[0].of.i64;
  uint64_t status = read64(40), detail = read64(48);
  printf("runtime=wasmtime-50.0.1 tag=%" PRId64 " status=%" PRIu64
         " detail=%" PRIu64 " module_load_ms=%" PRIu64 " exec_ms=%" PRIu64 "\n",
         tag, status, detail, compile_ns / 1000000, wall_ns / 1000000);
  if (tag || status) {
    wasmtime_module_delete(mod);
    wasmtime_store_delete(store);
    wasm_engine_delete(engine);
    host_rc = 1;
    return NULL;
  }
  if (read64(120) || read64(128) != 1) {
    uint64_t digits = read64(128), code = 0;
    unsigned count = 0;
    while (digits != 1) {
      if (count >= 8) fail("compiler_refusal_magnitude");
      expect_object(digits, 257);
      uint64_t byte = read64(digits + 16);
      if (byte > 255) fail("compiler_refusal_digit");
      code |= byte << (8 * count++);
      digits = read64(digits + 8);
    }
    printf("compiler_refusal_code=%s%" PRIu64 "\n", read64(120) ? "-" : "", code);
    wasmtime_module_delete(mod);
    wasmtime_store_delete(store);
    wasm_engine_delete(engine);
    host_rc = 1;
    return NULL;
  }
  const unsigned char magic[5] = {'\0', 'a', 's', 'm', 1};
  uint64_t p = read64(136), count = 0;
  if (p == 1) {
    puts("compiler_refusal=empty_output");
    wasmtime_module_delete(mod);
    wasmtime_store_delete(store);
    wasm_engine_delete(engine);
    host_rc = 1;
    return NULL;
  }
  FILE *output = fopen(host_argv[4], "wb");
  if (!output) fail("seed_output");
  while (p != 1) {
    expect_object(p, 258);
    if (count >= mem_size / 32) fail("seed_output_list_cycle");
    unsigned byte = output_byte(read64(p + 8));
    if (count < 5 && byte != magic[count]) fail("seed_output_header");
    if (fputc((int)byte, output) == EOF) fail("seed_output_write");
    ++count;
    p = read64(p + 16);
  }
  if (fclose(output) || count < 6) fail("seed_output_size_or_write");
  printf("output_bytes=%" PRIu64 "\n", count);
  wasmtime_module_delete(mod);
  wasmtime_store_delete(store);
  wasm_engine_delete(engine);
  host_rc = 0;
  return NULL;
}

int main(int argc, char **argv) {
  host_argc = argc;
  host_argv = argv;
  pthread_attr_t attr;
  pthread_t thread;
  if (pthread_attr_init(&attr)) fail("seed_thread");
  size_t try_stacks[3] = {
    (size_t)2048 * 1024 * 1024,
    (size_t)1536 * 1024 * 1024,
    (size_t)1024 * 1024 * 1024
  };
  int stack_ok = 0;
  for (int i = 0; i < 3; ++i) {
    if (!pthread_attr_setstacksize(&attr, try_stacks[i])) {
      host_pstack_bytes = try_stacks[i];
      stack_ok = 1;
      break;
    }
  }
  if (!stack_ok || pthread_create(&thread, &attr, worker, NULL))
    fail("seed_thread");
  pthread_attr_destroy(&attr);
  if (pthread_join(thread, NULL)) fail("seed_thread_join");
  return host_rc;
}
