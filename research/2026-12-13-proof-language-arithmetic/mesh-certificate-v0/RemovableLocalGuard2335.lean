import LocalizedQuotientExtension2335
import NamedRootPointPanel2235
import BernsteinPointwiseLocal2150
set_option autoImplicit false
namespace CoefficientPole.RemovableLocalGuard2335
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open CutAudit (lt)
open NamedContinuity (Center)
open NamedGraph (constant)
open MetricChart (Close)
open RelationalTail (Family Lower Upper)
open NamedMultiplicity2315 (TailAway)
open BernsteinLocalMargin2140 (NamedAway named_away_iff)
open BernsteinPointwiseLocal2150 (radius)
open RationalReduction2325 (Result residualDen Removable)
open NamedRootUniquenessInterface2225 (RootAt)
open PoleFixture (In)

private theorem tr {a b c : Value} (L : le a b) (R : le b c) : le a c :=
  Spike.Stack.transV L R

theorem relativeChart {a b : Value} (O : le a b) {X : Family} (C : Center a b X)
    {j : Int} (J : 0<j) :
    ∃ u v, le a u ∧ le u v ∧ le v b ∧ (lt a b → lt u v) ∧
      Center u v X ∧ (u=a ∨ Lower X u) ∧ (v=b ∨ Upper X v) ∧
      ∀ x, In u v x → Close j X (constant x) := by
  obtain ⟨l,r,L,R,H⟩ := MetricChart.chart C.1 C.2.1 J
  have LR : lt l r := CutShape.separated C.1 L R
  have LB : lt l b := by
    apply Int.lt_of_not_ge
    intro E
    exact NamedRootPointPanel2235.below_not_lower C (CutShape.lower_closed E L)
  have AR : lt a r := by
    apply Int.lt_of_not_ge
    intro E
    exact NamedRootPointPanel2235.above_not_upper C (CutShape.upper_closed E R)
  by_cases AL : a.v*l.d≤l.v*a.d
  · by_cases RB : r.v*b.d≤b.v*r.d
    · exact ⟨l,r,AL,Int.le_of_lt LR,RB,fun _ => LR,
        ⟨C.1,C.2.1,fun _ T => CutShape.lower_closed (Int.le_of_lt T) L,
          fun _ T => CutShape.upper_closed (Int.le_of_lt T) R⟩,
        Or.inr L,Or.inr R,fun x X => H x X.1 X.2⟩
    · have BR : le b r := Int.le_of_lt (Int.lt_of_not_ge RB)
      exact ⟨l,b,AL,Int.le_of_lt LB,Int.le_refl _,fun _ => LB,
        ⟨C.1,C.2.1,fun _ T => CutShape.lower_closed (Int.le_of_lt T) L,C.2.2.2⟩,
        Or.inr L,Or.inl rfl,fun x X => H x X.1 (tr X.2 BR)⟩
  · have LA : le l a := Int.le_of_lt (Int.lt_of_not_ge AL)
    by_cases RB : r.v*b.d≤b.v*r.d
    · exact ⟨a,r,Int.le_refl _,Int.le_of_lt AR,RB,fun _ => AR,
        ⟨C.1,C.2.1,C.2.2.1,fun _ T => CutShape.upper_closed (Int.le_of_lt T) R⟩,
        Or.inl rfl,Or.inr R,fun x X => H x (tr LA X.1) X.2⟩
    · have BR : le b r := Int.le_of_lt (Int.lt_of_not_ge RB)
      exact ⟨a,b,Int.le_refl _,O,Int.le_refl _,id,C,Or.inl rfl,Or.inl rfl,
        fun x X => H x (tr LA X.1) (tr X.2 BR)⟩

/-- A tail apartness receipt supplies a rational subwindow, even at a
    boundary of the original window. The reciprocal margin is explicit. -/
theorem localGuard (p : Row) {a b : Value} (O : le a b) {X : Family}
    (C : Center a b X) (T : TailAway p a b X) :
    ∃ u v k, le a u ∧ le u v ∧ le v b ∧ (lt a b → lt u v) ∧
      Center u v X ∧ (u=a ∨ Lower X u) ∧ (v=b ∨ Upper X v) ∧ 0<k ∧
      NamedAway p u v k := by
  obtain ⟨k,K,n,N⟩ := T
  obtain ⟨R,A⟩ := BernsteinPointwiseLocal2150.neighborhood p a b O X C k K n N
  obtain ⟨u,v,AU,UV,VB,W,C',U,V,H⟩ := relativeChart O C R
  refine ⟨u,v,2*k,AU,UV,VB,W,C',U,V,Int.mul_pos (by decide) K,
    (named_away_iff _ _ _ _).mpr ?_⟩
  intro x I
  exact A x ⟨tr AU I.1,tr I.2 VB⟩ (H x I)

theorem removableGuard {p q : Row} (R : Result p q) {a b : Value} (O : le a b)
    {X : Family} (H : Removable R a b X) :
    ∃ u v k, le a u ∧ le u v ∧ le v b ∧ (lt a b → lt u v) ∧
      Center u v X ∧ 0<k ∧ NamedAway (residualDen R) u v k := by
  obtain ⟨u,v,k,AU,UV,VB,W,C,_,_,K,G⟩ := localGuard _ O H.2.2.1.1 H.2.2.2
  exact ⟨u,v,k,AU,UV,VB,W,C,K,G⟩

open LocalizedQuotientExtension2335 (Captures)

theorem captureSides {a b u v : Value} {X : Family} (C : Center a b X)
    (U : u=a ∨ Lower X u) (V : v=b ∨ Upper X v) : Captures a b u v X := by
  obtain ⟨⟨w,L⟩,⟨z,R⟩⟩ := CutShape.inhabited C.1 C.2.1
  have P : ∃ k : Int, 0<k ∧ ∀ x, In a b x → Close k X (constant x) → le u x := by
    rcases U with rfl|S
    · exact ⟨1,by decide,fun _ H _ => H.1⟩
    · obtain ⟨k,K,I⟩ := MetricChart.inside C.1 S R
      exact ⟨k,K,fun x _ H => Int.le_of_lt (I x H).1⟩
  have Q : ∃ k : Int, 0<k ∧ ∀ x, In a b x → Close k X (constant x) → le x v := by
    rcases V with rfl|S
    · exact ⟨1,by decide,fun _ H _ => H.2⟩
    · obtain ⟨k,K,I⟩ := MetricChart.inside C.1 L S
      exact ⟨k,K,fun x _ H => Int.le_of_lt (I x H).2⟩
  obtain ⟨k,K,P⟩ := P
  obtain ⟨l,L,Q⟩ := Q
  let n := (k+l).toNat
  refine ⟨n,fun j J x W H => ⟨P x W (NamedContinuity.clip K ?_ H),
    Q x W (NamedContinuity.clip L ?_ H)⟩⟩
  · dsimp only [n] at J
    omega
  · dsimp only [n] at J
    omega

theorem localCaptured (p : Row) {a b : Value} (O : le a b) {X : Family}
    (C : Center a b X) (T : TailAway p a b X) :
    ∃ u v k, le a u ∧ le u v ∧ le v b ∧ (lt a b → lt u v) ∧
      Center u v X ∧ Captures a b u v X ∧ 0<k ∧ NamedAway p u v k := by
  obtain ⟨u,v,k,AU,UV,VB,W,Q,U,V,K,H⟩ := localGuard p O C T
  exact ⟨u,v,k,AU,UV,VB,W,Q,captureSides C U V,K,H⟩

theorem localRemovable {p q : Row} (R : Result p q) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (O : lt a b) {X : Family} (H : Removable R a b X) :
    ∃ u v k, le a u ∧ lt u v ∧ le v b ∧ Center u v X ∧
      Captures a b u v X ∧ 0<k ∧ NamedAway (residualDen R) u v k ∧
      RelationalTail.Supply (ReducedCompletionAgreement2330.punctured p q a b X) ∧
      NamedGraph.Agree (ReducedCompletionAgreement2330.punctured p q a b X)
        (ReducedCompletionAgreement2330.reduced R u v X) := by
  obtain ⟨u,v,k,AU,_,VB,W,C,G,K,T⟩ :=
    localCaptured _ (Int.le_of_lt O) H.2.2.1.1 H.2.2.2
  exact ⟨u,v,k,AU,W O,VB,C,G,K,T,
    LocalizedQuotientExtension2335.localized R Q O H.2.2.1.1 C G K T⟩

#print axioms captureSides
#print axioms localCaptured
#print axioms localRemovable
#print axioms relativeChart
#print axioms localGuard
#print axioms removableGuard
end CoefficientPole.RemovableLocalGuard2335
