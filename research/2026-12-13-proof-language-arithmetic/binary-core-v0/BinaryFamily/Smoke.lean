import BinaryFamily.Transport

namespace BinaryFamily
open FamilyBinary FreeProofAction

example : Bin.parse [false,true]=none := by decide
example : Bin.parse []=none := by decide
example : replay [true,false,false,true,false,true] [true,false,true] [true,true,true] [true,false]=some true := by decide
example : replay [true,false,false,true,false,true] [true,false,true] [true,false,false,false] [true,false]=some false := by decide
example : replay [false,true] [true,false,true] [true,true,true] [true,false]=none := by decide

def unaryFixture : Nat → Body
  | 0 => .x
  | n+1 => .app (unaryFixture n)

#eval (toBinary (unaryFixture 37)).bits
#eval ((Bin.fromUnaryCount 37).add (Bin.fromUnaryCount 5)).bits
#eval ((Bin.fromUnaryCount 37).mul (Bin.fromUnaryCount 5)).bits

end BinaryFamily
