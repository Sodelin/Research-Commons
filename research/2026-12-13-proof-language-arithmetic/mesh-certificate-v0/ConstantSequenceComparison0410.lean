import CofinalCompletedLimitUnique0120
set_option autoImplicit false
namespace CoefficientPole.ConstantSequenceComparison0410
open ModulusZone (Value)
open RelationalTail (Family Supply)
open NamedGraph (Agree constant)
open MetricChart (Close)
open MovingWindow (Near)
open SignedOrderCore (mulPos positive)
open CompletedConvergenceAlias0110 (Converges)

theorem constantClose {x y : Value} {k : Int} (N : Near k x y) : Close k (constant x) (constant y) := by
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
  exact N

theorem shift {F : Nat → Family} {X : Family} (H : Converges F X) (m : Nat) :
    Converges (fun n => F (n+m)) X := by
  intro k K
  obtain ⟨d,D⟩ := H k K
  exact ⟨d,fun n N => D (n+m) (Nat.le_trans N (Nat.le_add_right _ _))⟩

/-- Rational sequences with a cofinally vanishing paired error cannot
    yield distinct completed points, regardless of their readout names. -/
theorem sameLimit {f g : Nat → Value} {X Y : Family}
    (F : Converges (fun n => constant (f n)) X)
    (G : Converges (fun n => constant (g n)) Y)
    (H : ∀ j : Int, 0<j → ∃ m : Nat, ∀ n, m≤n → Near j (f n) (g n)) : Agree X Y := by
  have V (j : Int) (J : 0<j) : Close j X Y := by
    have J2 := mulPos (positive 1) J
    have J4 := mulPos (positive 1) J2
    obtain ⟨m,M⟩ := F (2*(2*j)) J4
    obtain ⟨n,N⟩ := G (2*j) J2
    obtain ⟨k,K⟩ := H (2*(2*j)) J4
    let i := max m (max n k)
    have I : m≤i := Nat.le_max_left _ _
    have J0 : n≤i := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have K0 : k≤i := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have S (v : Value) : Supply (constant v) := fun p => ⟨v,p,Nat.le_refl _,rfl⟩
    exact NamedContinuity.join (S (g i))
      (NamedContinuity.join (S (f i)) (NamedContinuity.reverse (M i I)) (constantClose (K i K0)))
      (N i J0)
  constructor
  · intro j J
    obtain ⟨n,N⟩ := V j J
    exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · intro j J
    obtain ⟨n,N⟩ := V j J
    exact ⟨n,fun y x Y X => (N x y X Y).1⟩

#print axioms sameLimit
#print axioms shift
end CoefficientPole.ConstantSequenceComparison0410
