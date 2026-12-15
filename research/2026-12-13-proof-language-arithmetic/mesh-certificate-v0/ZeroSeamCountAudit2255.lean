import CubicThreeFixture2250
import DoubleRootAudit2240
import MonotoneRootChain2250
set_option autoImplicit false
namespace CoefficientPole.ZeroSeamCountAudit2255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedGraph (Agree constant)
open RelationalTail (Family)
open DirectMonotoneCell2245 (Monotone)
open NamedRootUniquenessInterface2225 (RootAt)
open WindowSlope (le)
open MonotoneRootChain2250 (crossNum)
open CubicThreeFixture2250 (repeated a u v b)

theorem zero_neighbors (p : Row) (a q b : Value) (AQ : le a q) (QB : le q b)
    (S : (read p q).v=0) (ML : Monotone p a q) (MR : Monotone p q b)
    (X Y : Family) (L : RootAt p a q X) (R : RootAt p q b Y) :
    Agree X (constant q) ∧ Agree Y (constant q) ∧ Agree X Y := by
  have A : PoleFixture.In a q q := ⟨AQ,Int.le_refl _⟩
  have B : PoleFixture.In q b q := ⟨Int.le_refl _,QB⟩
  have F := DirectMonotoneCell2245.unique p AQ ML X (constant q) L
    ⟨BernsteinLocalMargin2140.rationalCenter A,BernsteinConstantZero2200.rational_named_zero p a q q A S⟩
  have G := DirectMonotoneCell2245.unique p QB MR Y (constant q) R
    ⟨BernsteinLocalMargin2140.rationalCenter B,BernsteinConstantZero2200.rational_named_zero p q b q B S⟩
  have W : RelationalTail.Supply (constant q) := fun n => ⟨q,n,Nat.le_refl _,rfl⟩
  exact ⟨F,G,NamedGraph.trans W F ⟨G.2,G.1⟩⟩

theorem equal_cut_zero {p : Row} {a b : Value} (S : AdjacentSplice.Same a b)
    (A : (read p a).v=0) : (read p b).v=0 :=
  (MasonSupportZero.zeroRecode (MasonRootFiber.readInput p S)).mp A

theorem consecutive_zero_alias (p : Row) {a b : Value} (AB : le a b)
    (M : Monotone p a b) (A : (read p a).v=0) (B : (read p b).v=0) :
    AdjacentSplice.Same a b := by
  change _ ≤ _ at AB
  by_cases C : a.v*b.d < b.v*a.d
  · have X : PoleFixture.In a b a := ⟨Int.le_refl _,AB⟩
    have Y : PoleFixture.In a b b := ⟨AB,Int.le_refl _⟩
    rcases M with M|M
    · have H := M a b X Y C
      unfold CutAudit.lt at H
      rw [A,B,Int.zero_mul,Int.zero_mul] at H
      exact False.elim (Int.lt_irrefl _ H)
    · have H := M a b X Y C
      unfold CutAudit.lt at H
      rw [A,B,Int.zero_mul,Int.zero_mul] at H
      exact False.elim (Int.lt_irrefl _ H)
  · exact Int.le_antisymm AB (Int.le_of_not_gt C)

def z (x : Int) : Nat := if x=0 then 1 else 0
def ownStep (x y : Int) : Nat := crossNum x y-z x

theorem ownStepExact (x y : Int) : ownStep x y+z x=crossNum x y := by
  by_cases H : x=0
  · subst x
    by_cases Y : 0≤y
    · simp [ownStep,z,crossNum,Y]
    · have FY : y≤0 := Int.le_of_lt (Int.lt_of_not_ge Y)
      simp [ownStep,z,crossNum,Y,FY]
  · simp [ownStep,z,H]

def owned (x : Int) : List Int → Nat
  | [] => 0
  | y::ys => ownStep x y + owned y ys

def interior : List Int → Nat
  | [] => 0
  | [_] => 0
  | x::y::ys => z x + interior (y::ys)

def closed (x : Int) : List Int → Nat
  | [] => z x
  | [y] => crossNum x y
  | y::t::ts => crossNum x y + closed y (t::ts)

theorem count_telescopes (x : Int) (ys : List Int) :
    closed x ys = z x + owned x ys + interior ys := by
  induction ys generalizing x with
  | nil => simp [closed,owned,interior]
  | cons y ys I =>
    cases ys with
    | nil =>
      simp only [closed,owned,interior,Nat.add_zero]
      rw [Nat.add_comm,ownStepExact]
    | cons t ts =>
      simp only [closed,owned,interior]
      have E := I y
      have F := ownStepExact x y
      simp only [owned] at E
      omega

def corrected : List Int → Nat
  | [] => 0
  | x::ys => z x + owned x ys

theorem repeated_runtime :
    let vals := [a,u,v,b].map (fun x => (read repeated x).v)
    vals=[0,4,0,4] ∧ corrected vals = 2 ∧ corrected [0,4,0,0,0,4] = 2 := by decide

#print axioms zero_neighbors
#print axioms consecutive_zero_alias
#print axioms count_telescopes
#print axioms repeated_runtime
end CoefficientPole.ZeroSeamCountAudit2255
