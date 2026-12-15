import BernsteinLocalMarginNamed2145
import BernsteinPellRunner2140
import PellAudit
set_option autoImplicit false
namespace CoefficientPole.BernsteinNamedPell2145
open BernsteinLocalMargin2140 BernsteinPellRunner2140
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGuardRational (read)
open RationalProgram (Away)
theorem rationalPointwise (x : Value) (I : PoleFixture.In (atom 0) (atom 1) x) :
    ∃ k : Int, 0<k ∧ Away k (read pellRow x) := by
  have P := positive x I
  let y := read pellRow x
  refine ⟨y.d,y.pos,Or.inl ?_⟩
  have H : 1 ≤ y.v := P
  simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt y.pos)

theorem noUniformNamed (k : Int) (K : 0<k) :
    ¬ NamedAway pellRow (atom 0) (atom 1) k := by
  intro H
  obtain ⟨neg,N⟩ := signedOfAway _ _ _ (by decide : WindowSlope.le (atom 0) (atom 1)) k K
    ((named_away_iff _ _ _ _).mp H)
  exact noOrientedRawMargin neg 1 k (by decide) K N

#print axioms rationalPointwise
#print axioms noUniformNamed
open RelationalTail (Family Late Sep)
open PellAudit (Pell)
def invPell : Family := fun i y => ∃ x, Pell i x ∧ y.v=x.d ∧ y.d=x.v

theorem supplyI (n : Nat) : ∃ y, invPell n y := by
  obtain ⟨x,H,_⟩ := (PellAudit.both n).1
  exact ⟨⟨x.d,x.v,Int.lt_of_lt_of_le x.pos H.2.1⟩,x,H,rfl,rfl⟩

theorem win {i : Nat} {y : Value} (H : invPell i y) : PoleFixture.In (atom 0) (atom 1) y := by
  obtain ⟨x,P,A,B⟩ := H
  simp only [PoleFixture.In,WindowSlope.le,atom,Int.zero_mul,Int.one_mul,Int.mul_one,A,B]
  exact ⟨Int.le_of_lt x.pos,P.2.1⟩

theorem centerI : NamedContinuity.Center (atom 0) (atom 1) invPell := by
  refine ⟨fun n => by obtain ⟨y,H⟩ := supplyI n; exact ⟨y,n,Nat.le_refl _,H⟩,?_,?_,?_⟩
  · intro k K
    obtain ⟨n,T⟩ := PellAudit.input_cauchy k K
    refine ⟨n,?_⟩
    rintro u v ⟨i,I,x,P,A,B⟩ ⟨j,J,y,Q,C,D⟩ S
    apply T y x ⟨j,J,Q⟩ ⟨i,I,P⟩
    unfold RelationalTail.Sep at *
    rw [A,B,C,D,Int.mul_comm y.v x.v,Int.mul_comm x.d y.v,Int.mul_comm y.d x.v] at S
    exact Int.le_trans (Int.mul_le_mul P.2.1 Q.2.1 (Int.le_of_lt y.pos) (Int.le_of_lt (Int.lt_of_lt_of_le x.pos P.2.1))) S
  · intro z L
    simp only [CutAudit.lt,atom,Int.mul_one,Int.zero_mul] at L
    refine ⟨z.d,z.pos,0,?_⟩
    rintro u ⟨i,I,x,P,A,B⟩
    unfold RelationalTail.Sep
    rw [A,B]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt z.pos)
    have E := Int.mul_le_mul_of_nonneg_right (show z.v ≤ -1 by omega) (Int.le_of_lt (Int.lt_of_lt_of_le x.pos P.2.1))
    rw [Int.neg_mul,Int.one_mul] at E
    have F := Int.mul_pos x.pos z.pos
    omega
  · intro z L
    simp only [CutAudit.lt,atom,Int.mul_one,Int.one_mul] at L
    refine ⟨z.d,z.pos,0,?_⟩
    rintro u ⟨i,I,x,P,A,B⟩
    unfold RelationalTail.Sep
    rw [A,B,Int.mul_comm x.v z.d]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt z.pos)
    have E := Int.mul_le_mul_of_nonneg_right (show z.d+1 ≤ z.v by omega) (Int.le_of_lt (Int.lt_of_lt_of_le x.pos P.2.1))
    rw [Int.add_mul,Int.one_mul,Int.mul_comm z.d x.v] at E
    have F := Int.mul_le_mul_of_nonneg_right P.2.1 (Int.le_of_lt z.pos)
    omega

abbrev img := namedImage pellRow (atom 0) (atom 1) invPell

theorem witness (k : Int) (K : 0<k) (n : Nat) :
    ∃ y, Late img n y ∧ MovingWindow.Near k (atom 0) y := by
  obtain ⟨m,T⟩ := centerI.2.1 ((n:Int)+1) (by omega)
  obtain ⟨x,H⟩ := supplyI (m+k.toNat)
  have X : Late invPell m x := ⟨_,Nat.le_add_right _ _,H⟩
  have C : MetricChart.Close ((n:Int)+1) invPell (NamedGraph.constant x) := by
    refine ⟨m,?_⟩
    rintro y z Y ⟨_,_,rfl⟩
    exact ⟨T _ _ X Y,T _ _ Y X⟩
  refine ⟨read pellRow x,⟨n,Nat.le_refl _,x,win H,C,rfl⟩,?_⟩
  obtain ⟨z,P,A,B⟩ := H
  have E : sq x.v x.d ≤ 1 := by
    unfold sq
    rw [A,B]
    have G := P.2.2
    unfold PellAudit.defect at G
    have J : 2*(z.d*z.d)-z.v*z.v = -1 ∨ 2*(z.d*z.d)-z.v*z.v = 0 ∨ 2*(z.d*z.d)-z.v*z.v = 1 := by
      by_cases h : 2*(z.d*z.d)-z.v*z.v = -1
      · exact .inl h
      by_cases e : 2*(z.d*z.d)-z.v*z.v = 0
      · exact .inr (.inl e)
      exact .inr (.inr (by omega))
    rcases J with j|j|j <;> rw [j] <;> decide
  have pos := positive x (win (show invPell (m+k.toNat) x from ⟨z,P,A,B⟩))
  have D : x.d ≤ x.d*x.d := by
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right (show 1≤x.d from x.pos) (Int.le_of_lt x.pos)
  have DD : x.d*x.d ≤ den4 x.d := by
    simpa only [den4,Int.one_mul] using Int.mul_le_mul_of_nonneg_right (show 1≤x.d*x.d from Int.mul_pos x.pos x.pos) (Int.le_of_lt (Int.mul_pos x.pos x.pos))
  have F := P.1
  have G := P.2.1
  have d : k < den4 x.d := by omega
  have U := Int.mul_le_mul_of_nonneg_left E (Int.le_of_lt K)
  rw [Int.mul_one] at U
  have R := Int.mul_lt_mul_of_pos_left (Int.lt_of_le_of_lt U d) x.pos
  rw [Int.mul_left_comm] at R
  have Y : k*(read pellRow x).v < (read pellRow x).d := by rw [(exactParts x).1,(exactParts x).2]; exact R
  have J := Int.mul_pos K pos
  simp only [MovingWindow.Near,RelationalTail.Sep,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero,Int.zero_sub,Int.mul_neg]
  exact ⟨Int.not_le.mpr Y,Int.not_le.mpr (by omega)⟩

theorem actualRoot : NamedGraph.Agree img (NamedGraph.constant (atom 0)) := by
  have near (k : Int) (K : 0<k) : ∃ n, ∀ y, Late img n y → MovingWindow.Near k (atom 0) y := by
    have L := Int.mul_pos (show (0:Int)<2 by decide) K
    obtain ⟨n,T⟩ := namedCauchy (p:=pellRow) centerI _ L
    obtain ⟨x,X,C⟩ := witness _ L n
    exact ⟨n,fun y Y => ⟨fun S => (RelationalTail.split S x).elim C.1 (T _ _ Y X),
      fun S => (RelationalTail.split S x).elim (T _ _ X Y) C.2⟩⟩
  constructor
  · intro k K
    obtain ⟨n,H⟩ := near k K
    refine ⟨n,?_⟩
    rintro x y X ⟨_,_,rfl⟩
    exact (H x X).1
  · intro k K
    obtain ⟨n,H⟩ := near k K
    refine ⟨n,?_⟩
    rintro x y ⟨_,_,rfl⟩ Y
    exact (H y Y).2
#print axioms centerI
#print axioms witness
#print axioms actualRoot

end CoefficientPole.BernsteinNamedPell2145
