-- provenance: FIPS PUB 180-4 §6.2.2 (SHA-256) pure UInt32 implementation for
-- canonical statement_q hashing inside dkbatch without external processes.

set_option autoImplicit false

namespace Rsx.FromDedukti.Batch

private def k256 : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def hexDigit (n : UInt32) : Char :=
  let v := (n &&& 0xf).toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def u32ToHex (x : UInt32) : String := Id.run do
  let mut s := ""
  for k in [0, 1, 2, 3, 4, 5, 6, 7] do
    let shift : UInt32 := (28 - 4 * k).toUInt32
    s := s.push (hexDigit (x >>> shift))
  return s

/-- Compute 64-char lowercase hex SHA-256 of `ba`. -/
def sha256Bytes (ba : ByteArray) : String := Id.run do
  let len := ba.size
  let bitLen : UInt64 := len.toUInt64 * 8
  -- Pad to multiple of 64 bytes: 0x80, zeros, 8-byte big-endian bit length
  let rem := (len + 9) % 64
  let padZeros := if rem == 0 then 0 else 64 - rem
  let total := len + 1 + padZeros + 8
  let mut msg := ByteArray.mkEmpty total
  msg := msg ++ ba
  msg := msg.push 0x80
  for _ in [:padZeros] do
    msg := msg.push 0
  for k in [:8] do
    let shift : UInt64 := (56 - 8 * k).toUInt64
    msg := msg.push ((bitLen >>> shift) &&& 0xff).toUInt8

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let mut w : Array UInt32 := mkArray 64 0

  let blocks := total / 64
  for blk in [:blocks] do
    let base := blk * 64
    for i in [:16] do
      let p := base + i * 4
      let b0 := msg[p]!.toUInt32
      let b1 := msg[p + 1]!.toUInt32
      let b2 := msg[p + 2]!.toUInt32
      let b3 := msg[p + 3]!.toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + k256[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

@[inline] def sha256Str (s : String) : String :=
  sha256Bytes s.toUTF8

end Rsx.FromDedukti.Batch
