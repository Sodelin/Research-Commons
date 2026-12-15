import LocalSquareSubstitution
import DenseRationalSquareObstruction
import RationalSquareDescent1605
set_option autoImplicit false
namespace LocalSquareStrictness
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open RationalDensity (Graph Dense)
open MovingWindow (atom)
open AdjacentSplice (Same)
open SquareTaggedTransport (sq square_le)
open SquarePreimageAdmission (PreimageDense)
open RationalSquareObstruction (OddTag squarePulled)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree constant)
open Spike.Stack (transV)
def five_quarters : Value := ⟨5,4,by decide⟩
def three_halves : Value := ⟨3,2,by decide⟩
def nine_sixteenths : Value := ⟨9,16,by decide⟩
def graph : Graph := fun z v=>(le z (atom 2) ∨ OddTag z) ∧ Same v (atom 1)

theorem target : Integrates graph (atom 1) (atom 4) := by
  have d : Dense graph (atom 1) (atom 4) := by
    intro t p q atb tb pt tq
    obtain ⟨z,v,a,b,c,e,h,f⟩ := DenseRationalSquareObstruction.dense (atom 1) t p q atb tb pt tq
    exact ⟨z,v,a,b,c,e,.inr h,f⟩
  exact DenseConstantIntegral.integrates (by change (1:Int)<4; decide) d (fun _ _ e=>e.2)

theorem local_density : PreimageDense graph (atom 1) five_quarters := by
  intro t p q atb tb pt tq
  have l : le (sq five_quarters) (atom 2) := by change (25:Int)≤32; decide
  exact ⟨t,atb,tb,pt,tq,sq t,atom 1,⟨.inl (transV (square_le atb tb) l),rfl⟩,rfl⟩

theorem missing_global : ¬PreimageDense graph (atom 1) (atom 2) := by
  intro d
  have p : lt three_halves (atom 2) := by change (3:Int)<4; decide
  obtain ⟨x,_,_,l,_,z,w,⟨lo|odd,_⟩,e⟩ := d (atom 2) three_halves (atom 3)
    (by change (1:Int)≤2; decide) (refl _) p (by change (2:Int)<3; decide)
  · have h := StrictSquareWindow.strictly_increasing (show 0<three_halves.v from by decide) l
    have c : lt (atom 2) (sq three_halves) := by change (8:Int)<9; decide
    have z := GaugeReplay.carryLe e.symm rfl lo
    exact noLt (transV (weak h) z) c
  · exact RationalSquareDescent.no_square_tag z x odd e

theorem strict_example :
    Integrates (squarePulled graph) (atom 1) five_quarters ∧
    Agree (ordinary (squarePulled graph) (atom 1) five_quarters) (constant nine_sixteenths) ∧
    ¬Integrates (squarePulled graph) (atom 1) (atom 2) := by
  have p : LocalSquareSubstitution.Enclosed (atom 1) five_quarters :=
    ⟨refl _,(by change (4:Int)<5; decide),(by change (5:Int)≤8; decide)⟩
  have s := (SquareSubintervalReadout.local_iff target p.1 p.2.1 p.2.2).mp local_density
  have j := (IntrinsicNamedAddition.restrict target
    (show le (atom 1) (sq (atom 1)) from refl _)
    (show lt (sq (atom 1)) (sq five_quarters) from by change (16:Int)<25; decide)
    (show le (sq five_quarters) (atom 4) from by change (25:Int)≤64; decide)).1
  have c : Agree (ordinary graph (sq (atom 1)) (sq five_quarters)) (constant nine_sixteenths) :=
    DenseConstantIntegral.agreement (G:=graph) (a:=sq (atom 1)) (b:=sq five_quarters) (w:=atom 1)
      (fun _ _ e=>e.2)
  exact ⟨s.1,NamedGraph.trans j.1 s.2 c,fun h=>missing_global ((SquareSubstitutionIff.exact target).mpr
    ⟨h,(SquareSubintervalReadout.exact_ordinary target (refl _) (by change (1:Int)<2; decide) (refl _))⟩)⟩

#print axioms target
#print axioms local_density
#print axioms missing_global
#print axioms strict_example
end LocalSquareStrictness
