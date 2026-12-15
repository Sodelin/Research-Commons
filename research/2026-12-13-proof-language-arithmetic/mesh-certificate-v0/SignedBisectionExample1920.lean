import SignedBisection1920
set_option autoImplicit false
namespace SignedBisectionExample
open MovingWindow (atom)
open RationalProgram (Form eval Safe)
open RationalProgram.Unsafe (denom)
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open NamedGraph (Agree image constant)
open BracketRootInterface (Name)

def zero_bracket : BracketRootInterface.Packet (eval denom) :=
  SignedBisection.packet (eval denom) (a:=atom 1) (b:=atom 2)
    (by change (1:Int)*1 ≤ 2*1; decide) (by decide) (by decide)

theorem represented :
    CutShape.IsCut (Name zero_bracket) ∧
      Agree (image (fun x y=> y=eval denom x) (Name zero_bracket)) (constant (atom 0)) := by
  apply SignedBisection.program
  exact ⟨⟨True.intro,True.intro⟩,True.intro⟩

#print axioms represented
end SignedBisectionExample
