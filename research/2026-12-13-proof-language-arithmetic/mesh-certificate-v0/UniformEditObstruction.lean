import OrdinaryDenseEdits
import EndpointPuncture
import OrdinaryUnboundedPoint
set_option autoImplicit false
namespace UniformEditObstruction
open ModulusZone (Value)
open RationalDensity (Graph)
open MovingWindow (atom)
open AdjacentSplice (Same)
open WindowSlope (le)
open CutAudit (lt)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open OrdinaryTag (ordinary)
open SignedOrderCore PairArithmetic

def fiber (n : Nat) (v : Value) := le (atom 0) v ∧ le v (atom (Int.ofNat n))

def stage (n : Nat) : Graph :=
  OrdinaryPointEdit.edit (atom 0) (OrdinaryDenseEdits.flat (atom 0)) (fiber n)

def limit : Graph := fun t v => ∃ n, stage n t v

private theorem ab : lt (atom 0) (atom 1) := positive 0

private theorem base : Integrates (OrdinaryDenseEdits.flat (atom 0)) (atom 0) (atom 1) :=
  ⟨OrdinaryTag.supply.mpr ⟨ab,fun x _ _ a b p q=>⟨x,atom 0,a,b,p,q,rfl⟩⟩,
    OrdinaryDenseEdits.flat_cut⟩

theorem finite_all (n : Nat) : Integrates (stage n) (atom 0) (atom 1) ∧
    SameTests (OrdinaryDenseEdits.flat (atom 0)) (stage n) (atom 0) (atom 1) :=
  EndpointPuncture.left_replacement ab base ⟨atom 0,atom (Int.ofNat n),fun _ h=>h⟩

theorem increasing {m n : Nat} (e : m≤n) (t v : Value) : stage m t v → stage n t v := by
  rintro (h|⟨p,l,u⟩)
  · exact .inl h
  right
  refine ⟨p,l,?_⟩
  have q : (Int.ofNat m) ≤ Int.ofNat n := by
    induction e with
    | refl => exact refl _
    | @step k _ ih =>
      have hn : (Int.ofNat k) < Int.ofNat (k+1) := by
        apply (gap _ _).mpr
        change (0:Int) < (Int.ofNat k+1)-Int.ofNat k
        rw [Int.sub_eq_add_neg, PairArithmetic.comm (Int.ofNat k), PairArithmetic.asc,
          PairArithmetic.inverse,Int.add_zero]
        exact positive 0
      exact tri ih (weak hn)
  change v.v*1 ≤ Int.ofNat m*v.d at u
  change v.v*1 ≤ Int.ofNat n*v.d
  exact tri u (rightScale v.pos q)

private theorem zero (x : Value) : limit x (atom 0) := by
  refine ⟨0,?_⟩
  by_cases h : Same x (atom 0)
  · exact .inr ⟨h,refl _,refl _⟩
  · exact .inl ⟨h,rfl⟩

theorem infinite_fails : ¬ Integrates limit (atom 0) (atom 1) := by
  intro i
  apply OrdinaryUnboundedPoint.no_cut (t:=atom 0) (refl _) (weak ab) i.1 _ i.2
  intro u
  let n := u.v.natAbs+1
  let w := atom (Int.ofNat n)
  refine ⟨w,⟨n,.inr ⟨rfl,?_,refl _⟩⟩,?_⟩
  · change (0:Int)*1 ≤ (Int.ofNat n)*1
    rw [Int.zero_mul,timesComm _ 1,Int.one_mul]
    exact weak (positive u.v.natAbs)
  · have u1 : u.v < Int.ofNat n := by
      dsimp [n]
      cases u.v with
      | ofNat k =>
        apply (gap _ _).mpr
        change (0:Int) < (Int.ofNat k+1)-Int.ofNat k
        rw [Int.sub_eq_add_neg, PairArithmetic.comm (Int.ofNat k), PairArithmetic.asc,
          PairArithmetic.inverse,Int.add_zero]
        exact positive 0
      | negSucc k =>
        apply weakStrict (b:=0)
        · change Int.NonNeg (0-Int.negSucc k)
          rw [Int.negSucc_eq,Int.sub_eq_add_neg,Int.neg_neg,PairArithmetic.comm 0,Int.add_zero]
          exact Int.NonNeg.mk (k+1)
        · exact positive (k+1)
    have dn : (1:Int)≤u.d := u.pos
    have wn : 0<Int.ofNat n := positive _
    change u.v * 1 < Int.ofNat n * u.d
    rw [timesComm _ 1,Int.one_mul]
    have p := scale wn dn
    rw [timesComm _ 1,Int.one_mul] at p
    exact tri u1 p

#print axioms finite_all
#print axioms increasing
#print axioms infinite_fails
end UniformEditObstruction
