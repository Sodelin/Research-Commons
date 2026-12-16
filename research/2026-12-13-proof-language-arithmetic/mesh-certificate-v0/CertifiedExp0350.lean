import ExpRepresented0350
import LogInverseBracket0350
set_option autoImplicit false
namespace CoefficientPole.CertifiedExp0350
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open MovingWindow (atom)
open NamedGraph (Agree constant)
open RelationalTail (Lower Upper Sep Supply)
open ReciprocalIntegrable0335 (graph integrable)
open IntrinsicDirectedAnchor (intrinsic)
open LogPositivity0335 (interval)
open LogInverseBracket0350 (Bracket point)
open ExpRepresented0350 (one LocalTests homeOrigin)

def exp {h l r : Value} (B : Bracket h l r) : Point := point B

theorem localTests {h l r : Value} (B : Bracket h l r) : LocalTests h l r (exp B) :=
  ⟨LogInverseBracket0350.aMem B,LogInverseBracket0350.bMem B,
    fun _ W X => (LogInverseBracket0350.allL B (LogInverseBracket0350.inputAboveOne B W)).mp X,
    fun _ W X => (LogInverseBracket0350.allU B (LogInverseBracket0350.inputAboveOne B W)).mp X⟩

def inChart {h l r : Value} (B : Bracket h l r) : Inside one r (exp B) :=
  ExpRepresented0350.inside (Int.le_of_lt B.start) (Int.le_refl _) (localTests B)

theorem logExp {h l r : Value} (B : Bracket h l r) :
    Agree (intrinsic graph (homeOrigin B.start B.ordered) (inChart B)) (constant h) :=
  ExpRepresented0350.exact B.start B.ordered (localTests B)

theorem uniqueSolution {h l r : Value} (B : Bracket h l r) {X : Point} (HX : Inside one r X)
    (E : Agree (intrinsic graph (homeOrigin B.start B.ordered) HX) (constant h)) :
    CutHost.Same (exp B) X :=
  ExpRepresented0350.uniqueOn (by decide : 0<one.v)
    (TubePatch.smaller B.start (Int.le_of_lt B.ordered)) (Int.le_refl _) B.start
    B.ordered (Int.le_refl _) (homeOrigin B.start B.ordered) (inChart B) HX (localTests B) E

theorem independent {h l r l' r' : Value} (B : Bracket h l r) (C : Bracket h l' r') :
    CutHost.Same (exp B) (exp C) :=
  ExpRepresented0350.sameAcrossBrackets B.start B.ordered C.start C.ordered (localTests B) (localTests C)

private theorem constantSupply (h : Value) : Supply (constant h) :=
  fun n => ⟨h,n,Nat.le_refl _,rfl⟩

private theorem constantUpper {x y : Value} (H : lt x y) : Upper (constant x) y := by
  have P : (1:Int)≤ y.v*x.d-x.v*y.d := (SignedOrderCore.gap _ _).mp H
  have S : Sep (x.d*y.d) x y :=
    by simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt (Int.mul_pos x.pos y.pos))
  refine ⟨_,Int.mul_pos x.pos y.pos,0,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact S

/-- A strict separation of requested heights gives a rational input test
    separating the two constructed values, without any shared bracket. -/
theorem strict {h g l r l' r' : Value} (B : Bracket h l r) (C : Bracket g l' r')
    (HG : lt h g) : less (exp B) (exp C) := by
  let O := homeOrigin B.start B.ordered
  let X := inChart B
  have A : 0<one.v := by decide
  have AB := TubePatch.smaller B.start (Int.le_of_lt B.ordered)
  have I := integrable A AB
  obtain ⟨m,M1,M2⟩ := CutHost.dense (CutHost.embed.mpr HG)
  obtain ⟨s,S,T⟩ := LogSeamCuts0345.positiveRoom (CutHost.embed.mp M2)
  have SP : 0<s.v := by
    change (0:Int)*s.d<s.v*1 at S
    simpa only [Int.zero_mul,Int.mul_one] using S
  obtain ⟨p,q,P,QB,PL,QU,N,_,_⟩ := ExpRepresented0350.brackets B.start B.ordered
    (Int.le_refl _) (localTests B) (s.d*one.d) (Int.mul_pos s.pos one.pos)
  have Q := TubePatch.smaller P (Int.le_of_lt (CutAudit.separated (exp B).core PL QU))
  let QI := ChartFreeDirectedFTC.inside_rat (Int.le_of_lt Q) QB
  have UZ := (FixedSorted.both (LogSeamCuts0345.ready I O X).1 (constantSupply h)
    (logExp B) m).2.mpr (constantUpper (CutHost.embed.mp M1))
  have D := RepresentedLogEndpoint0345.narrowRight A AB X QI PL QU SP N
  have H : Upper (intrinsic graph O QI) g := ((LogSeamCuts0345.seam I O X QI) g).2.mpr ⟨m,s,UZ,D,T⟩
  have HQ := (FixedSorted.both (ReciprocalIntegrable0335.ready A Q).1
    (LogSeamCuts0345.ready I O QI).1 (LogRepresentedRational0345.anchor A AB O QI (Int.le_refl _) Q QB) g).2.mpr H
  exact ⟨q,QU,(LogInverseBracket0350.allL C Q).mpr HQ⟩

private theorem upperRecode {F : RelationalTail.Family} {h g : Value}
    (E : AdjacentSplice.Same h g) (H : Upper F h) : Upper F g := by
  obtain ⟨j,J,n,N⟩ := H
  exact ⟨j,J,n,fun x X => GaugeReplay.carrySep rfl E (N x X)⟩

private theorem lowerRecode {F : RelationalTail.Family} {h g : Value}
    (E : AdjacentSplice.Same h g) (H : Lower F h) : Lower F g := by
  obtain ⟨j,J,n,N⟩ := H
  exact ⟨j,J,n,fun x X => GaugeReplay.carrySep E rfl (N x X)⟩

theorem sameHeight {h g l r l' r' : Value} (B : Bracket h l r) (C : Bracket g l' r')
    (E : AdjacentSplice.Same h g) : CutHost.Same (exp B) (exp C) := by
  refine LogInverseBracket0350.unique B (exp C) (fun x X => ?_) (fun x X => ?_)
  · have R := LogInverseBracket0350.rationalBelow C X
    exact ⟨fun H => upperRecode E.symm (R.mp H),fun H => R.mpr (upperRecode E H)⟩
  · have R := LogInverseBracket0350.rationalAbove C X
    exact ⟨fun H => lowerRecode E.symm (R.mp H),fun H => R.mpr (lowerRecode E H)⟩

/-- Exact order reflection as well as preservation, accepting rational
    aliases of the two heights instead of requiring normalized stocks. -/
theorem order {h g l r l' r' : Value} (B : Bracket h l r) (C : Bracket g l' r') :
    less (exp B) (exp C) ↔ lt h g := by
  refine ⟨?_,strict B C⟩
  intro L
  by_cases T : lt h g
  · exact T
  · by_cases R : lt g h
    · exact False.elim (CutHost.asymm L (strict C B R))
    · have E : AdjacentSplice.Same h g :=
        Int.le_antisymm (Int.le_of_not_gt R) (Int.le_of_not_gt T)
      obtain ⟨p,P,Q⟩ := L
      exact False.elim ((exp B).core.apart p ((sameHeight B C E p).1.mpr Q) P)

theorem equalIff {h g l r l' r' : Value} (B : Bracket h l r) (C : Bracket g l' r') :
    CutHost.Same (exp B) (exp C) ↔ AdjacentSplice.Same h g := by
  refine ⟨?_,sameHeight B C⟩
  intro E
  have F {X Y : Point} (S : CutHost.Same X Y) : ¬less X Y := by
    rintro ⟨p,P,Q⟩
    exact X.core.apart p ((S p).1.mpr Q) P
  have E' : CutHost.Same (exp C) (exp B) := fun p => ⟨(E p).1.symm,(E p).2.symm⟩
  exact Int.le_antisymm
    (Int.le_of_not_gt (fun H => F E' (strict C B H)))
    (Int.le_of_not_gt (fun H => F E (strict B C H)))

#print axioms sameHeight
#print axioms order
#print axioms equalIff
#print axioms logExp
#print axioms uniqueSolution
#print axioms independent
#print axioms strict
end CoefficientPole.CertifiedExp0350
