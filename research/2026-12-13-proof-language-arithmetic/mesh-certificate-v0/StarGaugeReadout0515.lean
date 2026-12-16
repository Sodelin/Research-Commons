import PairwiseGauge0510
import FiniteCounterexample0510
set_option autoImplicit false
namespace CoefficientPole.StarGaugeReadout0515
open CoefficientPole.PairwiseGauge0510 (GroupLaw realizes triangles)
universe u v
variable {I : Type u} {G : Type v} (L : GroupLaw G)

/-- A readable gauge choice and a complete repaired table, computed
    directly from the star, even if the original table is inconsistent. -/
def onePlacement (d : I → I → G) (o : I) (i : I) := d o i

def repair (d : I → I → G) (o i j : I) : G :=
  L.mul (L.inv (d o i)) (d o j)

theorem repairedRealizable (d : I → I → G) (o : I) :
    realizes L (repair L d o) (onePlacement d o) := fun _ _ => rfl

theorem repairedTriangles (d : I → I → G) (o : I) :
    triangles L (repair L d o) :=
  PairwiseGauge0510.necessary L (repairedRealizable L d o)

theorem preservesStar (d : I → I → G) (o : I) (H : d o o=L.unit) (i : I) :
    repair L d o o i=d o i := by
  unfold repair
  rw [H]
  have S := L.leftInv L.unit
  rw [L.rightUnit] at S
  rw [S,L.leftUnit]

theorem triangleAtIff (d : I → I → G) (o i j : I) :
    repair L d o i j=d i j ↔ L.mul (d o i) (d i j)=d o j := by
  constructor
  · intro H
    rw [←H,repair,←L.assoc,L.rightInv,L.leftUnit]
  · intro H
    have E := congrArg (L.mul (L.inv (d o i))) H
    rw [←L.assoc,L.leftInv,L.leftUnit] at E
    exact E.symm

/-- Passing only the triangles incident to the chosen star detects all
    other triangle constraints exactly, without a search for placements. -/
theorem fixedIff (d : I → I → G) (o : I) :
    (∀ i j, repair L d o i j=d i j) ↔ triangles L d :=
  ⟨fun H => PairwiseGauge0510.necessary L H,
    fun H => PairwiseGauge0510.reconstruct L H o⟩

theorem repairedUnique {d e : I → I → G} (o : I) (E : triangles L e)
    (H : ∀ i, e o i=d o i) (i j : I) : e i j=repair L d o i j := by
  have Q := PairwiseGauge0510.reconstruct L E o i j
  change L.mul (L.inv (e o i)) (e o j)=e i j at Q
  rw [H i,H j] at Q
  exact Q.symm

private def comparison [DecidableEq G] (d : I → I → G) (o : I) (ij : I × I) : Bool :=
  decide (repair L d o ij.1 ij.2=d ij.1 ij.2)

def mismatch [DecidableEq G] (d : I → I → G) (o : I) (pairs : List (I × I)) : Option (I × I) :=
  FiniteCounterexample0510.search (fun _ => true) (comparison L d o) pairs

theorem mismatchSound [DecidableEq G] {d : I → I → G} {o : I} {pairs : List (I × I)} {ij : I × I}
    (H : mismatch L d o pairs=some ij) :
    ij∈pairs ∧ L.mul (d o ij.1) (d ij.1 ij.2)≠d o ij.2 := by
  obtain ⟨M,_,F⟩ := FiniteCounterexample0510.found H
  exact ⟨M,fun E => Bool.noConfusion (F.symm.trans (decide_eq_true ((triangleAtIff L d o _ _).mpr E)))⟩

theorem noMismatch [DecidableEq G] {d : I → I → G} {o : I} {pairs : List (I × I)}
    (H : mismatch L d o pairs=none) :
    ∀ ij, ij∈pairs → repair L d o ij.1 ij.2=d ij.1 ij.2 :=
  fun ij M => of_decide_eq_true (FiniteCounterexample0510.noneIff.mp H ij M rfl)

inductive Readout (d : I → I → G) (o : I) : Type (max u v) where
  | coherent : realizes L d (onePlacement d o) → Readout d o
  | obstruction (i j : I) : L.mul (d o i) (d i j)≠d o j → Readout d o

/-- Computes the placement first, then compares against actual reports;
    exactly one finite pass on the supplied pair roster, not a search
    over coordinates, permutations, or possible placements. -/
def readout [DecidableEq G] (d : I → I → G) (o : I) (pairs : List (I × I))
    (cover : ∀ i j, (i,j)∈pairs) : Readout L d o :=
  match H : mismatch L d o pairs with
  | none => .coherent (fun i j => noMismatch L H (i,j) (cover i j))
  | some (i,j) => .obstruction i j (mismatchSound L H).2

/-- For a disconnected observation pattern, independent gauges on the
    two parts make some cross relationships genuinely undetermined. -/
theorem disconnected {b : I → Bool} {i j : I} (BI : b i=false) (BJ : b j=true)
    {a : G} (A : a≠L.unit) :
    ∃ f g : I → G,
      (∀ x y, b x=b y → L.mul (L.inv (f x)) (f y)=L.mul (L.inv (g x)) (g y)) ∧
      L.mul (L.inv (f i)) (f j)≠L.mul (L.inv (g i)) (g j) := by
  let f : I → G := fun _ => L.unit
  let g : I → G := fun x => if b x then a else L.unit
  refine ⟨f,g,fun x y H => ?_,?_⟩
  · change L.mul (L.inv L.unit) L.unit=L.mul (L.inv (g x)) (g y)
    have E : g x=g y := by unfold g; rw [H]
    rw [E,L.leftInv,L.leftInv]
  · have GI : g i=L.unit := by rw [show g i=(if b i then a else L.unit) from rfl,BI]; rfl
    have GJ : g j=a := by rw [show g j=(if b j then a else L.unit) from rfl,BJ]; rfl
    have E := L.leftInv L.unit
    rw [L.rightUnit] at E
    change L.mul (L.inv L.unit) L.unit ≠ L.mul (L.inv (g i)) (g j)
    rw [GI,GJ,E,L.leftUnit,L.leftUnit]
    exact fun e => A e.symm

#print axioms repairedUnique
#print axioms mismatchSound
#print axioms readout
#print axioms disconnected
end CoefficientPole.StarGaugeReadout0515

