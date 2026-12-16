import LebesgueMargin
import FiniteModulusSum
set_option autoImplicit false
namespace CoefficientPole.FiniteBufferedCover0240
open ModulusZone (Value)
open MovingWindow (Near)
open RelationalTail (Sep)
open WindowSlope (le)
open WindowOscillation (InWindow)
open CutAudit (lt)
open FiniteModulusSum (monotone)

structure Chart where
  outerLo : Value
  innerLo : Value
  innerHi : Value
  outerHi : Value
  left : lt outerLo innerLo
  inner : le innerLo innerHi
  right : lt innerHi outerHi
  localPrecision : Int
  positive : 0<localPrecision

def Chart.need (c : Chart) : Int :=
  max c.localPrecision (max (c.outerLo.d*c.innerLo.d) (c.innerHi.d*c.outerHi.d))

def cutoff (cells : List Chart) : Int := cells.foldr (fun c n => max c.need n) 1

def CoreCover (a b : Value) (cells : List Chart) : Prop :=
  ∀ x, InWindow x a b → ∃ c ∈ cells, le c.innerLo x ∧ le x c.innerHi

theorem cutoffPos (cells : List Chart) : 0<cutoff cells := by
  induction cells with
  | nil => decide
  | cons c cs I => exact Int.lt_of_lt_of_le I (Int.le_max_right c.need (cutoff cs))

theorem needLe {cells : List Chart} {c : Chart} (H : c∈cells) : c.need≤cutoff cells := by
  induction cells with
  | nil => contradiction
  | cons d ds I =>
    rcases List.mem_cons.mp H with E|E
    · subst d
      exact Int.le_max_left _ _
    · exact Int.le_trans (I E) (Int.le_max_right _ _)

private theorem sepFromLt {x y : Value} (H : lt x y) : Sep (x.d*y.d) x y := by
  change x.d*y.d ≤ (x.d*y.d)*(y.v*x.d-x.v*y.d)
  change x.v*y.d<y.v*x.d at H
  have T := Int.mul_le_mul_of_nonneg_left (show 1≤y.v*x.d-x.v*y.d by omega)
    (Int.le_of_lt (Int.mul_pos x.pos y.pos))
  simpa only [Int.mul_one] using T

/-- Both sides of the collar are explicit rational data. The chart's
    input precision is included in the very same cutoff. -/
theorem containsNear (c : Chart) {m : Int} (M : c.need≤m) {x y : Value}
    (IX : le c.innerLo x ∧ le x c.innerHi) (D : Near m x y) :
    lt c.outerLo y ∧ lt y c.outerHi := by
  let l := c.outerLo.d*c.innerLo.d
  let r := c.innerHi.d*c.outerHi.d
  have L : 0<l := Int.mul_pos c.outerLo.pos c.innerLo.pos
  have R : 0<r := Int.mul_pos c.innerHi.pos c.outerHi.pos
  have LM : l≤m := Int.le_trans (Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)) M
  have RM : r≤m := Int.le_trans (Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)) M
  constructor
  · apply Int.lt_of_not_ge
    intro Y
    have H := CutMesh.left L Y (CutMesh.right L IX.1 (sepFromLt c.left))
    exact (monotone L LM D).2 H
  · apply Int.lt_of_not_ge
    intro Y
    have H := CutMesh.right R Y (CutMesh.left R IX.2 (sepFromLt c.right))
    exact (monotone R RM D).1 H

/-- One numerical width for every sufficiently fine cell in a finite
    buffered cover. All points near its left endpoint share a single chart,
    chosen from the core cover; no appeal to a compactness principle. -/
theorem uniform {a b : Value} {cells : List Chart} (C : CoreCover a b cells) :
    ∃ m : Int, 0<m ∧ ∀ x, InWindow x a b →
      ∃ c ∈ cells, c.localPrecision≤m ∧ ∀ y, Near m x y → lt c.outerLo y ∧ lt y c.outerHi := by
  refine ⟨cutoff cells,cutoffPos cells,fun x X => ?_⟩
  obtain ⟨c,I,IX⟩ := C x X
  have M := needLe I
  exact ⟨c,I,Int.le_trans (Int.le_max_left ..) M,fun y D => containsNear c M IX D⟩

/-- Mesh version: one chart contains the entire fine cell including
    both endpoints and every rational tag between them. -/
theorem mesh {a b : Value} {cells : List Chart} (C : CoreCover a b cells) :
    ∃ m : Int, 0<m ∧ ∀ u v, InWindow u a b → le u v → ¬Sep m u v →
      ∃ c ∈ cells, c.localPrecision≤m ∧
        ∀ t, le u t → le t v → lt c.outerLo t ∧ lt t c.outerHi := by
  obtain ⟨m,M,H⟩ := uniform C
  refine ⟨m,M,fun u v U UV F => ?_⟩
  obtain ⟨c,I,P,T⟩ := H u U
  refine ⟨c,I,P,fun t UT TV => T t ⟨fun B => F (CutMesh.right M TV B),?_⟩⟩
  exact fun B => Int.not_le_of_gt (RelationalTail.pos M B) UT

#print axioms cutoffPos
#print axioms uniform
#print axioms mesh
end CoefficientPole.FiniteBufferedCover0240
