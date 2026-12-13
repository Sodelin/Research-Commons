import BinaryFamily

open FreeProofAction FamilyBinary BinaryFamily

def render (b : Bin) : String :=
  String.mk (b.bits.map (fun bit=>if bit then '1' else '0'))

def main : IO Unit := do
  let n := unaryFixture 37
  let dPred := unaryFixture 4
  let result := split dPred n
  let fs := [n,.app dPred,result.q,result.r].map (fun item=>render (toBinary item))
  IO.println (String.intercalate " " fs)
