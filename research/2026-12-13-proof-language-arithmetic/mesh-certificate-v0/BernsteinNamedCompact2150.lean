import BernsteinNamedFTC2145
set_option autoImplicit false
namespace CoefficientPole.BernsteinNamedCompact2150
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinLocalMargin2140 (NamedAway namedImage zeroSep rationalCenter named_away_iff)
open NamedContinuity (Center)
open NamedGraph (constant)
open RelationalTail (Family Late Sep)
open MetricChart (Close)
open RationalProgram (Away)
open MovingWindow (atom)
open WindowSlope (le)

def PointApart (p : Row) (a b : Value) : Prop :=
  ∀ X : Family, Center a b X → ∃ k : Int, 0<k ∧ ∃ n, ∀ y,
    Late (namedImage p a b X) n y → Sep k (atom 0) y ∨ Sep k y (atom 0)

def Budget (p : Row) (a b : Value) (B : Family × Int) : Prop :=
  Center a b B.1 ∧ 0<B.2 ∧ ∃ k : Int, 0<k ∧ ∀ t, PoleFixture.In a b t →
    Close B.2 B.1 (constant t) → Away k (read p t)

/-- Generic finite-subcover principle. The finite output only needs to
cover the rational observations; the input covers every admitted name. -/
def Compact (a b : Value) : Prop :=
  ∀ Good : (Family × Int) → Prop,
    (∀ X : Family, Center a b X → ∃ B : Family × Int,
      Good B ∧ Center a b B.1 ∧ 0<B.2 ∧ Close B.2 B.1 X) →
    ∃ L : List (Family × Int), (∀ B ∈ L, Good B) ∧
      ∀ t, PoleFixture.In a b t → ∃ B ∈ L, Close B.2 B.1 (constant t)

theorem localBudget (p : Row) {a b : Value} (AB : le a b) (H : PointApart p a b)
    {X : Family} (CX : Center a b X) :
    ∃ m : Int, Budget p a b (X,m) := by
  obtain ⟨k,K,n,T⟩ := H X CX
  let f := QuotientPacket.expression (MasonGuardPacket.coefficients p)
  let j := RationalProgram.need a b f (2*k)
  have J : 0<2*k := Int.mul_pos (by decide) K
  obtain ⟨P,M⟩ := RationalProgram.modulus (QuotientPacket.safe (MasonGuardPacket.coefficients p) (a:=a) (b:=b)) J
  change 0<j at P
  have JP : 0<2*j := Int.mul_pos (by decide) P
  refine ⟨2*j,CX,JP,2*k,J,?_⟩
  intro t I N
  let i := n+(2*j).toNat
  have qi : 0<(i:Int)+1 := SignedOrderCore.positive i
  obtain ⟨x,L,R,C⟩ := NamedContinuity.approximate AB CX qi
  have u : n≤i := Nat.le_add_right _ _
  have v : 2*j≤(i:Int)+1 := by dsimp only [i]; omega
  have B := NamedContinuity.join CX.1 (NamedContinuity.reverse (NamedContinuity.clip JP v C)) N
  obtain ⟨r,S⟩ := B
  have F := M x t ⟨L,R⟩ I (S _ _ ⟨r,Nat.le_refl _,rfl⟩ ⟨r,Nat.le_refl _,rfl⟩)
  have alias (z : Value) : AdjacentSplice.Same (RationalProgram.eval f z) (read p z) := by
    unfold f
    rw [QuotientPacket.expression_eval]
    exact MasonGuardPacket.readPacket p z
  apply (zeroSep (2*k) _).mp
  rcases T _ ⟨i,u,x,⟨L,R⟩,C,rfl⟩ with E|E
  · exact .inl ((RelationalTail.split E (read p t)).elim id
      (fun A => False.elim (F.2 (GaugeReplay.carrySep (alias t).symm (alias x).symm A))))
  · exact .inr ((RelationalTail.split E (read p t)).elim
      (fun A => False.elim (F.1 (GaugeReplay.carrySep (alias x).symm (alias t).symm A))) id)

theorem combine (p : Row) (a b : Value) (L : List (Family × Int))
    (H : ∀ B ∈ L, Budget p a b B) :
    ∃ k : Int, 0<k ∧ ∀ B ∈ L, ∀ t, PoleFixture.In a b t →
      Close B.2 B.1 (constant t) → Away k (read p t) := by
  induction L with
  | nil => exact ⟨1,by decide,fun _ C => False.elim (List.not_mem_nil C)⟩
  | cons B L ih =>
    obtain ⟨_,_,k,K,U⟩ := H B List.mem_cons_self
    obtain ⟨j,J,V⟩ := ih (fun C E => H C (List.mem_cons_of_mem B E))
    refine ⟨max k j,Int.lt_of_lt_of_le K (Int.le_max_left ..),?_⟩
    intro C E t I N
    cases E with
    | head => exact CanonicalSecantAway.away_monotone K (Int.le_max_left ..) (U t I N)
    | tail _ E => exact CanonicalSecantAway.away_monotone J (Int.le_max_right ..) (V C E t I N)

theorem uniform (p : Row) {a b : Value} (AB : le a b) (h : PointApart p a b) (c : Compact a b) :
    ∃ k : Int, 0<k ∧ NamedAway p a b k := by
  obtain ⟨L,GL,CL⟩ := c (Budget p a b) (fun X CX => by
    obtain ⟨m,M⟩ := localBudget p AB h CX
    exact ⟨(X,m),M,CX,M.2.1,NamedContinuity.close_of_agree ⟨CX.2.1,CX.2.1⟩ M.2.1⟩)
  obtain ⟨k,K,U⟩ := combine p a b L GL
  refine ⟨k,K,(named_away_iff p a b k).mpr ?_⟩
  intro t I
  obtain ⟨B,E,N⟩ := CL t I
  exact U B E t I N

theorem ordinary (p : Row) {a b : Value} (AB : le a b) (h : PointApart p a b)
    (c : Compact a b) (cs : List Value) : RawPointFTC.Ordinary p a b cs := by
  obtain ⟨k,K,U⟩ := uniform p AB h c
  exact BernsteinNamedFTC2145.ordinary K U AB cs

theorem guard_run (p : Row) {a b : Value} (AB : le a b) (W : 0<BernsteinWindow.gap a b)
    (h : PointApart p a b) (c : Compact a b) (cs : List Value) :
    ∃ n, (BernsteinUnscaledFTC2135.run p a b AB n cs).hasGuard=true := by
  obtain ⟨k,K,U⟩ := uniform p AB h c
  exact BernsteinLocalMargin2140.namedRun p a b AB W k K U cs

#print axioms guard_run
#print axioms localBudget
#print axioms combine
#print axioms uniform
#print axioms ordinary
end CoefficientPole.BernsteinNamedCompact2150
