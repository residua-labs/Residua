-- provenance: residua/tests/basic-data-wasm/progs/array/getopt_7.ref.lean@496d33adc4b99bd4d644889341fcbd4076e671c7 via export
-- stock ref getopt_7
def row : Nat → String
  | 0 => let a := Array.mk [0,1,2,3,4,5,6]; toString (match Array.get? a 0 with | some v => v+1 | none => 0) ++ ";" ++ toString 0 ++ "\n"
  | 1 => let a := Array.mk [0,1,2,3,4,5,6]; toString (match Array.get? a 3 with | some v => v+1 | none => 0) ++ ";" ++ toString 3 ++ "\n"
  | 2 => let a := Array.mk [0,1,2,3,4,5,6]; toString (match Array.get? a 7 with | some v => v+1 | none => 0) ++ ";" ++ toString 7 ++ "\n"
  | 3 => let a := Array.mk [0,1,2,3,4,5,6]; toString (match Array.get? a 8 with | some v => v+1 | none => 0) ++ ";" ++ toString 8 ++ "\n"
  | _ => ""
def rows : Nat → String → String
  | 0, acc => acc
  | k+1, acc => rows k (acc ++ row (4-1-k))
def main : IO Unit := IO.print (rows 4 "")
