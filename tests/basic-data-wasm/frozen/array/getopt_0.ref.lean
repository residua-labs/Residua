-- provenance: residua/tests/basic-data-wasm/progs/array/getopt_0.ref.lean@496d33adc4b99bd4d644889341fcbd4076e671c7 via export
-- stock ref getopt_0
def row : Nat → String
  | 0 => let a := Array.mk []; toString (match Array.get? a 0 with | some v => v+1 | none => 0) ++ ";" ++ toString 0 ++ "\n"
  | 1 => let a := Array.mk []; toString (match Array.get? a 1 with | some v => v+1 | none => 0) ++ ";" ++ toString 1 ++ "\n"
  | _ => ""
def rows : Nat → String → String
  | 0, acc => acc
  | k+1, acc => rows k (acc ++ row (2-1-k))
def main : IO Unit := IO.print (rows 2 "")
