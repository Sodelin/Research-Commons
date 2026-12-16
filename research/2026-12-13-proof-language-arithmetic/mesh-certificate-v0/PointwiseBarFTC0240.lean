import BisectionBadPath2155
import FiniteLayerCoverFTC0240
import LocalLayerSupply0240
import NamedCoverMidpoint2155
set_option autoImplicit false
namespace PointwiseBarFTC0240
open ModulusZone (Value)
open TubeFTC (NameGraph solid)
open ClosureTag (Inside)
open CutHost (Point rat)
open WindowSlope (le)
open CutAudit (lt)
open RateGate (Ready)
open RelationalTail (mid)
open GaugeBar (Bar Branch Left Right)
open FiniteLayerCoverFTC0240 (Buffered Holds outer BufferedChart)
open CoefficientPole.FiniteBufferedCover0240 (CoreCover)
open SignedOrderCore (weak refl)

private theorem branchBounds {a b : Value} {l r : Nat → Value}
    (AB : le a b) (H : Branch a b l r) (i : Nat) : le (l i) (r i) := by
  induction i with
  | zero => rw [H.1,H.2.1]; exact AB
  | succ i I =>
    obtain ⟨A,B⟩ := CoefficientPole.NamedCoverMidpoint2155.halves I
    rcases H.2.2 i with ⟨L,R⟩|⟨L,R⟩ <;> rw [L,R]
    · exact A
    · exact B

private theorem nest {a b : Value} {l r : Nat → Value} (AB : le a b) (H : Branch a b l r)
    {i j : Nat} (I : i≤j) : le (l i) (l j) ∧ le (r j) (r i) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero I]; exact ⟨refl _,refl _⟩
  | succ j IH =>
    rcases Nat.eq_or_lt_of_le I with E|E
    · rw [E]; exact ⟨refl _,refl _⟩
    obtain ⟨A,B⟩ := IH (Nat.le_of_lt_succ E)
    obtain ⟨D,F⟩ := CoefficientPole.NamedCoverMidpoint2155.halves (branchBounds AB H j)
    rcases H.2.2 j with ⟨L,R⟩|⟨L,R⟩ <;> rw [L,R]
    · exact ⟨A,FamilyFTC.trans F B⟩
    · exact ⟨FamilyFTC.trans A D,B⟩

private theorem lowerInhabited (a : Value) : ∃ p, lt p a := by
  refine ⟨⟨a.v-1,a.d,a.pos⟩,?_⟩
  change (a.v-1)*a.d<a.v*a.d
  rw [Int.sub_mul,Int.one_mul]
  have P := a.pos
  omega

private theorem upperInhabited (a : Value) : ∃ p, lt a p := by
  refine ⟨⟨a.v+1,a.d,a.pos⟩,?_⟩
  change a.v*a.d<(a.v+1)*a.d
  rw [Int.add_mul,Int.one_mul]
  have P := a.pos
  omega

def PointLocal (H : NameGraph) (a b : Value) : Prop :=
  ∀ T, Inside a b T → LocalLayerForwardFTC0235.LocalFine H a b T

/-- Convert point-local oscillation at every represented point into a
    finite explicit buffered cover, using only the stated bisection bar
    principle. No uniform continuity or pre-existing integral is input. -/
theorem buffered {H : NameGraph} {a b : Value} (AB : le a b) (B : Bar a b)
    (E : PointLocal H a b) : Buffered H a b := by
  intro k K
  let Q (u v : Value) := ∃ S : List BufferedChart, CoreCover u v S ∧
      ∀ c∈S, ∃ j : Int, 0<j ∧ Holds H a b (outer c) k j c.localPrecision
  refine B Q ?_ ?_
  · intro u v L R
    obtain ⟨A,AC,AL⟩ := L
    obtain ⟨B,BC,BR⟩ := R
    refine ⟨A++B,fun x X => ?_,?_⟩
    · by_cases X0 : le x (mid u v)
      · obtain ⟨c,C,F⟩ := AC x ⟨X.1,X0⟩
        exact ⟨c,List.mem_append.mpr (.inl C),F⟩
      · obtain ⟨c,C,F⟩ := BC x ⟨Int.le_of_lt (Int.lt_of_not_ge X0),X.2⟩
        exact ⟨c,List.mem_append.mpr (.inr C),F⟩
    · intro c C
      exact (List.mem_append.mp C).elim (AL c) (BR c)
  · intro l r P
    obtain ⟨alpha,A⟩ := lowerInhabited a
    obtain ⟨beta,C⟩ := upperInhabited b
    let T : Point := ⟨Left l,Right r,GaugeBar.cut P AB,
      ⟨alpha,0,by simpa only [P.1] using A⟩,⟨beta,0,by simpa only [P.2.1] using C⟩⟩
    have I : Inside a b T := ⟨fun _ N => ⟨0,P.1.symm ▸ N⟩,fun _ N => ⟨0,P.2.1.symm ▸ N⟩⟩
    obtain ⟨j,m,J,M,p,q,⟨i,L⟩,⟨d,R⟩,F⟩ := E T I k K
    let n := max i d
    have LP := TubePatch.smaller L (nest AB P (Nat.le_max_left i d)).1
    have RP := TubePatch.larger (nest AB P (Nat.le_max_right i d)).2 R
    let c : BufferedChart := ⟨p,l n,r n,q,LP,branchBounds AB P n,RP,m,M⟩
    refine ⟨n,⟨[c],fun x X => ⟨c,List.mem_cons_self,X⟩,?_⟩⟩
    intro c' C0
    have Z := List.mem_singleton.mp C0
    subst c'
    exact ⟨j,J,fun x y v w AX AY X Y A B Q => F x y v w AX.1 AX.2 AY.1 AY.2 X.1 X.2 Y.1 Y.2 A B Q⟩

theorem integrate {H : NameGraph} {a b : Value} (AB : lt a b) (B : Bar a b)
    (E : PointLocal H a b) (D : CoefficientPole.LocalLayerSupply0240.ReadyDomain H a b) :
    Ready (solid H a b (rat a) (rat b)) ∧ ∀ T, Inside a b T → TubeUniform.Differentiates H a b T :=
  FiniteLayerCoverFTC0240.bufferedFTC AB (CoefficientPole.LocalLayerSupply0240.denseLayers D)
    (buffered (weak AB) B E)

/-- Optional classical discharge. Prefer `integrate` when a bar
    certificate is available, to avoid importing classical choice. -/
theorem integrateClassical {H : NameGraph} {a b : Value} (AB : lt a b)
    (E : PointLocal H a b) (D : CoefficientPole.LocalLayerSupply0240.ReadyDomain H a b) :
    Ready (solid H a b (rat a) (rat b)) ∧ ∀ T, Inside a b T → TubeUniform.Differentiates H a b T :=
  integrate AB (CoefficientPole.BisectionBadPath2155.classical_bar a b) E D

#print axioms integrateClassical
#print axioms buffered
#print axioms integrate
end PointwiseBarFTC0240
