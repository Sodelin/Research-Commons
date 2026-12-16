import GuardedQuadraticQuotient0320
set_option autoImplicit false
namespace CoefficientPole.QuadraticFoldImage0320
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open CutAudit (lt)
open QuadraticChange0305 (change)
open QuadraticCriticalSplit0315 (critical)
open QuadraticChangeWindow0305 (same)
open GaugeReplay (carryLe)
open SignedOrderCore (refl)

private theorem weakInc (r s c : Value) {x y : Value} (H : CutAudit.lt x y → le (change r s c x) (change r s c y))
    (O : le x y) : le (change r s c x) (change r s c y) := by
  by_cases D : lt x y
  · exact H D
  · exact carryLe rfl (same r s c (Int.le_antisymm O (Int.le_of_not_gt D))) (refl _)

private theorem weakDec (r s c : Value) {x y : Value} (H : CutAudit.lt x y → le (change r s c y) (change r s c x))
    (O : le x y) : le (change r s c y) (change r s c x) := by
  by_cases D : lt x y
  · exact H D
  · exact carryLe (same r s c (Int.le_antisymm O (Int.le_of_not_gt D))) rfl (refl _)

theorem convex (r s c : Value) {a b d e : Value} (C : 0<c.v)
    (D : le d (change r s c (critical s c)))
    (EA : le (change r s c a) e) (EB : le (change r s c b) e) :
    ∀ t, InWindow t a b → InWindow (change r s c t) d e := by
  intro t T
  let z := critical s c
  have ⟨L,R⟩ := QuadraticCriticalSplit0315.convex r s c C
  by_cases U : le t z
  · have A := weakDec r s c (fun K => Int.le_of_lt (L t z K (refl _))) U
    have B := weakDec r s c (fun K => Int.le_of_lt (L a t K U)) T.1
    exact ⟨Spike.Stack.transV D A,Spike.Stack.transV B EA⟩
  · have F : le z t := Int.le_of_lt (Int.lt_of_not_ge U)
    have A := weakInc r s c (fun K => Int.le_of_lt (R z t K (refl _))) F
    have B := weakInc r s c (fun K => Int.le_of_lt (R t b K F)) T.2
    exact ⟨Spike.Stack.transV D A,Spike.Stack.transV B EB⟩

theorem concave (r s c : Value) {a b d e : Value} (C : c.v<0)
    (DA : le d (change r s c a)) (DB : le d (change r s c b))
    (E : le (change r s c (critical s c)) e) :
    ∀ t, InWindow t a b → InWindow (change r s c t) d e := by
  intro t T
  let z := critical s c
  have ⟨L,R⟩ := QuadraticCriticalSplit0315.concave r s c C
  by_cases U : le t z
  · have A := weakInc r s c (fun K => Int.le_of_lt (L a t K U)) T.1
    have B := weakInc r s c (fun K => Int.le_of_lt (L t z K (refl _))) U
    exact ⟨Spike.Stack.transV DA A,Spike.Stack.transV B E⟩
  · have F : le z t := Int.le_of_lt (Int.lt_of_not_ge U)
    have A := weakDec r s c (fun K => Int.le_of_lt (R t b K F)) T.2
    have B := weakDec r s c (fun K => Int.le_of_lt (R z t K (refl _))) F
    exact ⟨Spike.Stack.transV DB A,Spike.Stack.transV B E⟩

#print axioms convex
#print axioms concave
end CoefficientPole.QuadraticFoldImage0320
