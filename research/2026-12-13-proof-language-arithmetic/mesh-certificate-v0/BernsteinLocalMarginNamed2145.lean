import BernsteinBinaryRawRun2135
import FiniteMarginCover1845
import FixedScaleGuardScan1910
import NamedContinuity
set_option autoImplicit false
namespace CoefficientPole.BernsteinLocalMargin2140
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open DirectSignedRunner2125 (orient)
open BernsteinRawUniform2135 (RawMargin)
open RationalProgram (Away)
open MovingWindow (atom)
open NamedGraph (image constant)
open RelationalTail (Family Late Sep)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowSlope (le)

abbrev Cell := FiniteMarginCover.Cell

theorem coverMax (F : Value → Value) (cells : List Cell)
    (H : ∀ c ∈ cells, FiniteMarginCover.Local F c) :
    ∃ k : Int, 0<k ∧ ∀ c ∈ cells, ∀ t, PoleFixture.In c.1 c.2 t → Away k (F t) := by
  induction cells with
  | nil => exact ⟨1,by decide,fun _ C => False.elim (List.not_mem_nil C)⟩
  | cons c cs ih =>
    obtain ⟨i,I,A⟩ := FiniteMarginCover.local_scale F (H c List.mem_cons_self)
    obtain ⟨j,J,B⟩ := ih (fun d D => H d (List.mem_cons_of_mem c D))
    refine ⟨max i j,Int.lt_of_lt_of_le I (Int.le_max_left ..),?_⟩
    intro d D t T
    cases D with
    | head => exact CanonicalSecantAway.away_monotone I (Int.le_max_left ..) (A t T)
    | tail _ E => exact CanonicalSecantAway.away_monotone J (Int.le_max_right ..) (B d E t T)

theorem coverAway (F : Value → Value) (a b : Value) (cells : List Cell)
    (C : FiniteMarginCover.Covers cells a b)
    (H : ∀ c ∈ cells, FiniteMarginCover.Local F c) :
    ∃ k : Int, 0<k ∧ ∀ t, PoleFixture.In a b t → Away k (F t) := by
  obtain ⟨k,K,A⟩ := coverMax F cells H
  refine ⟨k,K,?_⟩
  intro t T
  obtain ⟨c,I,J⟩ := C t T
  exact A c I t J

private theorem posSide {x : Value} {k : Int} (K : 0<k) (H : x.d≤k*x.v) : 0<x.v := by
  apply Int.lt_of_not_ge
  intro Z
  have Q := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt K) Z
  exact (Int.not_le.mpr x.pos) (Int.le_trans H Q)

theorem signedOfAway (p : Row) (a b : Value) (AB : le a b)
    (k : Int) (K : 0<k) (H : ∀ t, PoleFixture.In a b t → Away k (read p t)) :
    ∃ negative : Bool, RawMargin (orient p negative) a b 1 k := by
  let cs := MasonGuardPacket.coefficients p
  let f := QuotientPacket.expression cs
  have safe : RationalProgram.Safe a b f := QuotientPacket.safe cs
  have K2 : 0<2*k := Int.mul_pos (by decide) K
  have alias (t : Value) : AdjacentSplice.Same (RationalProgram.eval f t) (read p t) := by
    unfold f
    rw [QuotientPacket.expression_eval]
    exact MasonGuardPacket.readPacket p t
  have ahead (t : Value) (T : PoleFixture.In a b t) : Away k (RationalProgram.eval f t) :=
    SquarefreeGuardTransfer.same_away K (alias t).symm (H t T)
  obtain ⟨g⟩ := StepMesh.supply AB (RationalProgram.need a b f (2*k))
  have passes : FixedScaleGuardScan.test f k g = true := by
    apply List.all_eq_true.mpr
    intro t T
    exact (FixedScaleGuardScan.sample_exact k _).mpr (ahead t (FixedScaleGuardScan.sample_inside g T))
  obtain ⟨P,N⟩ := RationalProgram.modulus safe K2
  have E := FixedScaleGuardScan.exact_scan (f:=f) (n:=k) g
  rw [passes] at E
  rcases GuardConverse.common E P N with L|R
  · refine ⟨false,?_⟩
    intro x X
    rcases H x X with A|B
    · simpa only [Int.one_mul] using A
    have M := (BernsteinRawUniform2135.same_margin (alias x) 1 (2*k)).mp (by simpa only [Int.one_mul] using L x X)
    have S : 0<(read p x).v := posSide K2 (by simpa only [Int.one_mul] using M)
    have T := posSide (x:=OrientedCut.neg (read p x)) K B
    change 0< -(read p x).v at T
    omega
  · refine ⟨true,?_⟩
    intro x X
    change 1*(read (RowSignReflection.reflected p) x).d ≤ k*(read (RowSignReflection.reflected p) x).v
    rw [RowSignReflection.read_eq]
    change 1*(read p x).d ≤ k*(-(read p x).v)
    rcases H x X with A|B
    · have U := (BernsteinRawUniform2135.same_margin (alias x) 1 (-(2*k))).mp
          (by rw [Int.neg_mul,←Int.mul_neg,Int.one_mul]; exact R x X)
      rw [Int.neg_mul,←Int.mul_neg,Int.one_mul] at U
      have T := posSide (x:=OrientedCut.neg (read p x)) K2 U
      have S := posSide K A
      change 0< -(read p x).v at T
      omega
    · simpa only [Int.one_mul] using B

def namedImage (p : Row) (a b : Value) (X : Family) : Family :=
  fun i y => ∃ x, PoleFixture.In a b x ∧ Close ((i:Int)+1) X (constant x) ∧ y=read p x

/-- The relational image is supplied even when the original name approaches
    a boundary from outside; no selector of in-window approximants is used. -/
theorem namedSupply {p : Row} {a b : Value} {X : Family} (AB : le a b) (H : Center a b X) :
    RelationalTail.Supply (namedImage p a b X) := by
  intro n
  obtain ⟨x,L,R,C⟩ := NamedContinuity.approximate AB H (SignedOrderCore.positive n)
  exact ⟨read p x,n,Nat.le_refl _,x,⟨L,R⟩,C,rfl⟩

private theorem near_of_close {k : Int} {x y : Value} (H : Close k (constant x) (constant y)) :
    MovingWindow.Near k x y := by
  obtain ⟨n,A⟩ := H
  exact A x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩

theorem namedCauchy {p : Row} {a b : Value} {X : Family} (H : Center a b X) :
    RelationalTail.Cauchy (namedImage p a b X) := by
  intro k K
  let cs := MasonGuardPacket.coefficients p
  let f := QuotientPacket.expression cs
  have safe : RationalProgram.Safe a b f := QuotientPacket.safe cs
  obtain ⟨M,B⟩ := RationalProgram.modulus safe K
  let j := RationalProgram.need a b f k
  change 0<j at M
  have J : 0<2*j := Int.mul_pos (by decide) M
  refine ⟨(2*j).toNat,?_⟩
  rintro u v ⟨i,I,x,Hx,CX,rfl⟩ ⟨l,L,y,Hy,CY,rfl⟩ S
  have A : 2*j≤(i:Int)+1 := by omega
  have D : 2*j≤(l:Int)+1 := by omega
  have NX := NamedContinuity.clip J A CX
  have NY := NamedContinuity.clip J D CY
  have T := B x y Hx Hy (near_of_close (NamedContinuity.join H.1 (NamedContinuity.reverse NX) NY))
  have alias (t : Value) : AdjacentSplice.Same (RationalProgram.eval f t) (read p t) := by
    unfold f
    rw [QuotientPacket.expression_eval]
    exact MasonGuardPacket.readPacket p t
  exact T.2 (GaugeReplay.carrySep (alias y).symm (alias x).symm S)

def NamedAway (p : Row) (a b : Value) (k : Int) : Prop :=
  ∀ X : Family, Center a b X → ∃ n, ∀ y, Late (namedImage p a b X) n y →
    Sep k (atom 0) y ∨ Sep k y (atom 0)

theorem rationalCenter {a b x : Value} (I : PoleFixture.In a b x) : Center a b (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_,?_,?_⟩
  · intro k K
    refine ⟨0,?_⟩
    rintro y z ⟨_,_,Y⟩ ⟨_,_,Z⟩ S
    change y=x at Y
    change z=x at Z
    subst y z
    change x.d*x.d ≤ k*(x.v*x.d-x.v*x.d) at S
    rw [Int.sub_self,Int.mul_zero] at S
    exact (Int.not_le.mpr (Int.mul_pos x.pos x.pos)) S
  · intro y L
    have T : CutAudit.lt y x := by
      have A := Int.mul_lt_mul_of_pos_right L x.pos
      have B := Int.mul_le_mul_of_nonneg_right I.1 (Int.le_of_lt y.pos)
      change y.v*x.d < x.v*y.d
      have E : (y.v*a.d)*x.d = (y.v*x.d)*a.d := by ac_rfl
      have F : (a.v*y.d)*x.d = (a.v*x.d)*y.d := by ac_rfl
      have G : (x.v*a.d)*y.d = (x.v*y.d)*a.d := by ac_rfl
      rw [E,F] at A
      rw [G] at B
      exact Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le A B) (Int.le_of_lt a.pos)
    exact ⟨y.d*x.d,Int.mul_pos y.pos x.pos,0,
      fun z ⟨_,_,Z⟩ => by
        change z=x at Z
        subst z
        change y.d*x.d ≤ (y.d*x.d)*(x.v*y.d-y.v*x.d)
        have N : 1≤x.v*y.d-y.v*x.d := by
          change y.v*x.d < x.v*y.d at T
          omega
        simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left N (Int.le_of_lt (Int.mul_pos y.pos x.pos))⟩
  · intro y R
    have T : CutAudit.lt x y := by
      have A := Int.mul_le_mul_of_nonneg_right I.2 (Int.le_of_lt y.pos)
      have B := Int.mul_lt_mul_of_pos_right R x.pos
      change x.v*y.d < y.v*x.d
      have E : (x.v*b.d)*y.d = (x.v*y.d)*b.d := by ac_rfl
      have F : (b.v*x.d)*y.d = (b.v*y.d)*x.d := by ac_rfl
      have G : (y.v*b.d)*x.d = (y.v*x.d)*b.d := by ac_rfl
      rw [E,F] at A
      rw [G] at B
      exact Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt A B) (Int.le_of_lt b.pos)
    exact ⟨x.d*y.d,Int.mul_pos x.pos y.pos,0,
      fun z ⟨_,_,Z⟩ => by
        change z=x at Z
        subst z
        change x.d*y.d ≤ (x.d*y.d)*(y.v*x.d-x.v*y.d)
        have N : 1≤y.v*x.d-x.v*y.d := by
          change x.v*y.d < y.v*x.d at T
          omega
        simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left N (Int.le_of_lt (Int.mul_pos x.pos y.pos))⟩

theorem zeroSep (k : Int) (y : Value) :
    (Sep k (atom 0) y ∨ Sep k y (atom 0)) ↔ Away k y := by
  simp only [RelationalTail.Sep,Away,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero,Int.zero_sub]

theorem named_away_iff (p : Row) (a b : Value) (k : Int) :
    NamedAway p a b k ↔ (∀ x, PoleFixture.In a b x → Away k (read p x)) := by
  constructor
  · intro H x I
    obtain ⟨n,T⟩ := H (constant x) (rationalCenter I)
    have Z := (rationalCenter I).2.1
    have C := NamedContinuity.close_of_agree (show NamedGraph.Agree (constant x) (constant x) from ⟨Z,Z⟩)
      (SignedOrderCore.positive n)
    exact (zeroSep k _).mp (T _ ⟨n,Nat.le_refl _,x,I,C,rfl⟩)
  · intro H X _
    refine ⟨0,?_⟩
    rintro y ⟨i,I,x,J,_,rfl⟩
    exact (zeroSep k _).mpr (H x J)

theorem namedRun (p : Row) (a b : Value) (AB : le a b) (W : 0<BernsteinWindow.gap a b)
    (k : Int) (K : 0<k) (H : NamedAway p a b k) (cs : List Value) :
    ∃ n, (BernsteinUnscaledFTC2135.run p a b AB n cs).hasGuard=true := by
  obtain ⟨sign,S⟩ := signedOfAway p a b AB k K ((named_away_iff p a b k).mp H)
  exact ⟨_, BernsteinBinaryRawRun2135.run p a b AB W sign 1 k (by decide) K S cs⟩

theorem coverRun (p : Row) (a b : Value) (AB : le a b) (W : 0<BernsteinWindow.gap a b)
    (cells : List Cell) (C : FiniteMarginCover.Covers cells a b)
    (H : ∀ c ∈ cells, FiniteMarginCover.Local (read p) c) (cs : List Value) :
    ∃ n, (BernsteinUnscaledFTC2135.run p a b AB n cs).hasGuard=true := by
  obtain ⟨k,K,A⟩ := coverAway (read p) a b cells C H
  exact namedRun p a b AB W k K ((named_away_iff p a b k).mpr A) cs

#print axioms coverMax
#print axioms signedOfAway
#print axioms namedSupply
#print axioms namedCauchy
#print axioms namedRun
#print axioms coverRun
end CoefficientPole.BernsteinLocalMargin2140
