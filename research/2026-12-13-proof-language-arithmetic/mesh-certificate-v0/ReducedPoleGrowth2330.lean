import NamedMultiplicity2315
import ExactQuotientAdmission2325
import FiniteRootCardinality2235
import NamedRootPointPanel2235
set_option autoImplicit false
namespace CoefficientPole.ReducedPoleGrowth2330
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RelationalTail (Family Late Supply)
open MovingWindow (atom)
open MetricChart (Close)
open NamedGraph (Agree constant)
open BernsteinLocalMargin2140 (namedImage)
open RationalProgram (Away inv)
open SquarefreeGuardTransfer (mag away_mag)
open PoleFixture (In)

def Beyond (M : Int) (v : Value) : Prop := M*v.d<mag v.v
def quotient (u v : Value) : Value := RealLinear.mul u (inv v)

private theorem magMul (u v : Int) : mag (u*v) = mag u*mag v := by
  unfold mag
  rw [Int.natAbs_mul]
  exact Int.ofNat_mul _ _

private theorem magPos {x : Int} (H : x≠0) : 0<mag x := by
  have S := Int.natAbs_pos.mpr H
  exact Int.ofNat_lt.mpr S

theorem inverseFields (v : Value) (H : v.v≠0) :
    (inv v).d = mag v.v ∧ mag (inv v).v = v.d := by
  unfold inv
  split
  · next P =>
    exact ⟨(Int.natAbs_of_nonneg (Int.le_of_lt P)).symm,
      Int.natAbs_of_nonneg (Int.le_of_lt v.pos)⟩
  · next P =>
    have R : 0< -v.v := by omega
    rw [dif_pos R]
    constructor
    · have S := Int.natAbs_of_nonneg (Int.le_of_lt R)
      rw [Int.natAbs_neg] at S
      exact S.symm
    · change mag (-v.d)=v.d
      unfold mag
      rw [Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (Int.le_of_lt v.pos)

theorem growth {u v : Value} {m k : Int} (M : 0<m) (K : 0<k)
    (N : Away k u) (D : ¬Away (m*k) v) (V : v.v≠0) :
    Beyond m (quotient u v) := by
  have U := (away_mag K).mp N
  have L : m*k*mag v.v < v.d := Int.lt_of_not_ge (fun H => D ((away_mag (Int.mul_pos M K)).mpr H))
  have A := Int.mul_le_mul_of_nonneg_right U
    (Int.le_of_lt (Int.mul_pos M (magPos V)))
  have UP : 0<mag u.v := by
    apply Int.lt_of_not_ge
    intro H
    exact (Int.not_le.mpr u.pos) (Int.le_trans U (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt K) H))
  have B := Int.mul_lt_mul_of_pos_left L UP
  have J := inverseFields v V
  unfold Beyond quotient RealLinear.mul
  dsimp only
  rw [J.1,magMul,J.2]
  have e : m*(u.d*mag v.v)=u.d*(m*mag v.v) := by ac_rfl
  have f : k*mag u.v*(m*mag v.v)=mag u.v*(m*k*mag v.v) := by ac_rfl
  rw [e]
  rw [f] at A
  exact Int.lt_of_le_of_lt A B

def Punctured (p d : Row) (a b : Value) (X : Family) : Family :=
  fun n w => ∃ x, In a b x ∧ Close ((n:Int)+1) X (constant x) ∧
    (read d x).v≠0 ∧ w=quotient (read p x) (read d x)

theorem eventuallyBeyond (p d : Row) (a b : Value) (X : Family)
    (N : ∃ k : Int, 0<k ∧ ∃ i, ∀ u, Late (namedImage p a b X) i u → Away k u)
    (Z : Agree (namedImage d a b X) (constant (atom 0))) (M : Int) :
    ∃ n, ∀ v, Late (Punctured p d a b X) n v → Beyond M v := by
  obtain ⟨k,K,i,I⟩ := N
  let m := max M 1
  have MM : 0<m := Int.lt_of_lt_of_le (by decide) (Int.le_max_right ..)
  obtain ⟨j,J⟩ := NamedMultiplicity2315.zeroTail Z (Int.mul_pos MM K)
  refine ⟨max i j,?_⟩
  rintro _ ⟨n,N,x,B,A,V,rfl⟩
  have B1 := I (read p x) ⟨n,Nat.le_trans (Nat.le_max_left ..) N,x,B,A,rfl⟩
  have B2 := J (read d x) ⟨n,Nat.le_trans (Nat.le_max_right ..) N,x,B,A,rfl⟩
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_max_left ..)
    (Int.le_of_lt (quotient (read p x) (read d x)).pos)) (growth MM K B1 B2 V)

def PuncturedInputSupply (d : Row) (a b : Value) (X : Family) : Prop :=
  ∀ n : Nat, ∃ x, In a b x ∧ Close ((n:Int)+1) X (constant x) ∧ (read d x).v≠0

theorem escapingMagnitudes (p d : Row) (a b : Value) (X : Family)
    (N : ∃ k : Int, 0<k ∧ ∃ i, ∀ u, Late (namedImage p a b X) i u → Away k u)
    (Z : Agree (namedImage d a b X) (constant (atom 0)))
    (S : PuncturedInputSupply d a b X) :
    Supply (Punctured p d a b X) ∧
    ∀ M : Int, ∃ n, ∀ v, Late (Punctured p d a b X) n v → Beyond M v := by
  refine ⟨?_,eventuallyBeyond p d a b X N Z⟩
  intro n
  obtain ⟨x,B,C,D⟩ := S n
  exact ⟨quotient (read p x) (read d x),n,Nat.le_refl _,x,B,C,D,rfl⟩


private theorem midpointInside {c d : Value} (H : CutAudit.lt c d) :
    CutAudit.lt c (RelationalTail.mid c d) ∧ CutAudit.lt (RelationalTail.mid c d) d := by
  have E : RelationalTail.Sep (c.d*d.d) c d := by
    have O := (SignedOrderCore.gap _ _).mp H
    change c.d*d.d ≤ (c.d*d.d)*(d.v*c.d-c.v*d.d)
    simpa only [Int.zero_add,Int.mul_one] using Int.mul_le_mul_of_nonneg_left O
      (Int.le_of_lt (Int.mul_pos c.pos d.pos))
  obtain ⟨L,R⟩ := RelationalTail.halve E
  have P := Int.mul_pos (show (0:Int)<2 by decide) (Int.mul_pos c.pos d.pos)
  exact ⟨RelationalTail.pos P L,RelationalTail.pos P R⟩

private theorem constantSupply (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

theorem avoidFinite (L : List Family)
    (H : ∀ X ∈ L, Supply X ∧ RelationalTail.Cauchy X)
    {c d : Value} (CD : CutAudit.lt c d) :
    ∃ x, In c d x ∧ ∀ X∈L, ¬Agree X (constant x) := by
  induction L generalizing c d with
  | nil => exact ⟨c,⟨Int.le_refl _,Int.le_of_lt CD⟩,fun _ M => False.elim (List.not_mem_nil M)⟩
  | cons X L ih =>
    let u := RelationalTail.mid c d
    let v := RelationalTail.mid u d
    have cu := (midpointInside CD).1
    have ud := (midpointInside CD).2
    have uv := (midpointInside ud).1
    have vd := (midpointInside ud).2
    have XS := H X List.mem_cons_self
    have R := (CleanCut.cut XS.1 XS.2).located u v uv
    have tr := @BernsteinDyadicCenter2155.trans
    rcases R with R|R
    · obtain ⟨x,I,N⟩ := ih (fun Y M => H Y (List.mem_cons_of_mem X M)) cu
      refine ⟨x,⟨I.1,tr I.2 (Int.le_of_lt ud)⟩,?_⟩
      intro Y M E
      cases M with
      | head =>
        obtain ⟨k,K,n,T⟩ := (QuotientNamedCut.same_cuts XS.1 (constantSupply x) E u).1.mp R
        exact (Int.not_le.mpr (RelationalTail.pos K (T x ⟨n,Nat.le_refl _,rfl⟩))) I.2
      | tail _ M => exact N Y M E
    · obtain ⟨x,I,N⟩ := ih (fun Y M => H Y (List.mem_cons_of_mem X M)) vd
      refine ⟨x,⟨tr (Int.le_of_lt cu) (tr (Int.le_of_lt uv) I.1),I.2⟩,?_⟩
      intro Y M E
      cases M with
      | head =>
        obtain ⟨k,K,n,T⟩ := (QuotientNamedCut.same_cuts XS.1 (constantSupply x) E v).2.mp R
        exact (Int.not_le.mpr (RelationalTail.pos K (T x ⟨n,Nat.le_refl _,rfl⟩))) I.1
      | tail _ M => exact N Y M E

def CofinalCells (a b : Value) (X : Family) : Prop :=
  ∀ n : Nat, ∃ c d : Value, CutAudit.lt c d ∧
    ∀ x, In c d x → In a b x ∧ Close ((n:Int)+1) X (constant x)

theorem puncturedOfPanel {d : Row} {a b : Value} {n : Nat}
    (P : FiniteRootCardinality2235.Panel d a b n) {X : Family}
    (C : CofinalCells a b X) : PuncturedInputSupply d a b X := by
  let L := List.ofFn (fun i => (P.rep i).val)
  have H (Y : Family) (M : Y∈L) : Supply Y ∧ RelationalTail.Cauchy Y := by
    obtain ⟨i,E⟩ := List.mem_ofFn.mp M
    rw [←E]
    exact ⟨(P.rep i).property.1.1,(P.rep i).property.1.2.1⟩
  intro j
  obtain ⟨c,e,O,T⟩ := C j
  obtain ⟨x,I,A⟩ := avoidFinite L H O
  have B := T x I
  refine ⟨x,B.1,B.2,?_⟩
  intro Z
  have R : NamedRootUniquenessInterface2225.RootAt d a b (constant x) :=
    ⟨BernsteinLocalMargin2140.rationalCenter B.1,BernsteinConstantZero2200.rational_named_zero d a b x B.1 Z⟩
  obtain ⟨i,E⟩ := P.complete ⟨constant x,R⟩
  exact A _ (List.mem_ofFn.mpr ⟨i,rfl⟩) ⟨E.2,E.1⟩


theorem cofinalCells {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (C : NamedContinuity.Center a b X) : CofinalCells a b X := by
  intro n
  obtain ⟨p,q,L,U,T⟩ := MetricChart.chart C.1 C.2.1 (SignedOrderCore.positive n)
  have PQ := CutShape.separated C.1 L U
  have PB : CutAudit.lt p b := by
    apply Int.lt_of_not_ge
    intro H
    exact NamedRootPointPanel2235.below_not_lower C (CutShape.lower_closed H L)
  have AQ : CutAudit.lt a q := by
    apply Int.lt_of_not_ge
    intro H
    exact NamedRootPointPanel2235.above_not_upper C (CutShape.upper_closed H U)
  let tr := @BernsteinDyadicCenter2155.trans
  by_cases AP : a.v*p.d≤p.v*a.d
  · by_cases QB : q.v*b.d≤b.v*q.d
    · exact ⟨p,q,PQ,fun x I => ⟨⟨tr AP I.1,tr I.2 QB⟩,T x I.1 I.2⟩⟩
    · exact ⟨p,b,PB,fun x I => ⟨⟨tr AP I.1,I.2⟩,T x I.1 (tr I.2 (Int.le_of_lt (Int.lt_of_not_ge QB)))⟩⟩
  · by_cases QB : q.v*b.d≤b.v*q.d
    · exact ⟨a,q,AQ,fun x I => ⟨⟨I.1,tr I.2 QB⟩,T x (tr (Int.le_of_lt (Int.lt_of_not_ge AP)) I.1) I.2⟩⟩
    · exact ⟨a,b,AB,fun x I => ⟨I,T x (tr (Int.le_of_lt (Int.lt_of_not_ge AP)) I.1)
        (tr I.2 (Int.le_of_lt (Int.lt_of_not_ge QB)))⟩⟩

theorem suppliedByPanel {d : Row} {a b : Value} {n : Nat}
    (P : FiniteRootCardinality2235.Panel d a b n) (AB : CutAudit.lt a b)
    {X : Family} (C : NamedContinuity.Center a b X) : PuncturedInputSupply d a b X :=
  puncturedOfPanel P (cofinalCells AB C)

#print axioms suppliedByPanel
#print axioms avoidFinite
#print axioms puncturedOfPanel
#print axioms growth
#print axioms eventuallyBeyond
#print axioms escapingMagnitudes
end CoefficientPole.ReducedPoleGrowth2330
