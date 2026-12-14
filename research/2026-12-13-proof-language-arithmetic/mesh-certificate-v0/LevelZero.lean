import LevelSigned
import ZeroOrdinary
import RationalAnchor
set_option autoImplicit false
namespace LevelZero
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open ReverseLocal (atPoint)
open WindowSlope (le)
variable {a b z : Value} {P F : Value → Family} {n : Nat}

theorem reading (e : Same a b) (r : ReadingLevels.rows F a b n z) : z.v=0 :=
  ZeroOrdinary.reading (G:=ReadingLevels.graph F n) e r

private theorem weak (e : Same a b) : le a b := by
  unfold le
  rw [show a.v*b.d=b.v*a.d from e]
  exact refl _

private theorem strict_trans {x y w : Value} (l : CutAudit.lt x y) (r : CutAudit.lt y w) :
    CutAudit.lt x w := by
  have p := ltScale w.pos l
  have q := ltScale x.pos r
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at p q ⊢
  exact weakStrict (SignedOrderCore.weak p) q

/-- The reading predicate may change arbitrarily between levels, or even
    be empty at every level. The empty table still exists when there is no span. -/
theorem supply_any (R : Nat → Value → Value → Prop) (e : Same a b) :
    Supply (fun j => WindowAddition.window (R j) a b j) := by
  intro j
  obtain ⟨x,y⟩ := WindowSupply.raw (G:=R j)
    (weak e) (fun _ l r => False.elim (noLt (weak e.symm) (strict_trans l r))) j
  exact ⟨x,j,Nat.le_refl _,y⟩

theorem supply (e : Same a b) : Supply (ReadingLevels.rows F a b) :=
  supply_any (ReadingLevels.graph F) e

private theorem zero_cauchy {S : Family}
    (p : ∀ n z, S n z → z.v=0) : Cauchy S := by
  intro k hk
  refine ⟨0,?_⟩
  rintro x y ⟨_,_,u⟩ ⟨_,_,v⟩ bad
  have t := RelationalTail.pos hk bad
  rw [p _ _ u,p _ _ v,zeroTimes,zeroTimes] at t
  exact noLt (refl _) t

private theorem at_zero {S : Family} (s : Supply S)
    (p : ∀ n z, S n z → z.v=0) : RationalAnchor.At S (MovingWindow.atom 0) := by
  apply RationalAnchor.strict _ (zero_cauchy p)
  intro n
  obtain ⟨y,j,h,t⟩ := s n
  exact ⟨y,⟨j,h,t⟩,by
    change y.v*1=0*y.d
    rw [p _ _ t,zeroTimes,zeroTimes]⟩

theorem tests_any (R : Nat → Value → Value → Prop) (e : Same a b) :
    RationalAnchor.At (fun j => WindowAddition.window (R j) a b j) (MovingWindow.atom 0) :=
  at_zero (supply_any R e) (fun _ _ => ZeroOrdinary.reading e)

theorem tests (e : Same a b) : RationalAnchor.At (ReadingLevels.rows F a b) (MovingWindow.atom 0) :=
  tests_any (ReadingLevels.graph F) e

theorem reverse (e : Same a b) (s : Supply (atPoint P a)) (c : Cauchy (atPoint P a)) :
    Supply (ReadingLevels.rows F a b) ∧ Cauchy (ReadingLevels.rows F a b) ∧
    CutShape.IsCut (ReadingLevels.rows F a b) ∧
    ∀ q, (Lower (ReadingLevels.rows F a b) q ↔ Lower (GaugeWindow.increment P a b) q) ∧
      (Upper (ReadingLevels.rows F a b) q ↔ Upper (GaugeWindow.increment P a b) q) := by
  let G : Value → Value → Prop := fun _ _ => False
  have t := (ZeroOrdinary.zero (G:=G) e s c).2.2
  have qg := tests_any (fun _ => G) e
  have sr := supply (F:=F) e
  have cr := zero_cauchy (S:=ReadingLevels.rows F a b) (fun _ _ => reading e)
  exact ⟨sr,cr,CleanCut.cut sr cr,fun q =>
    ⟨((tests (F:=F) e q).1.trans (qg q).1.symm).trans (t q).1,
     ((tests (F:=F) e q).2.trans (qg q).2.symm).trans (t q).2⟩⟩

def Result (P F : Value → Family) (a b : Value) :=
    Supply (ReadingLevels.rows F a b) ∧ Cauchy (ReadingLevels.rows F a b) ∧
    CutShape.IsCut (ReadingLevels.rows F a b) ∧
    ∀ q, (Lower (ReadingLevels.rows F a b) q ↔ Lower (GaugeWindow.increment P a b) q) ∧
      (Upper (ReadingLevels.rows F a b) q ↔ Upper (GaugeWindow.increment P a b) q)

theorem necessary (e : Same a b) (h : Result P F a b) : Cauchy (atPoint P a) := by
  let G : Value → Value → Prop := fun _ _ => False
  have sg := supply_any (fun _ => G) e
  have cg := ZeroOrdinary.cauchy (G:=G) e
  have qg := tests_any (fun _ => G) e
  apply ZeroOrdinary.necessary (G:=G) e
  refine ⟨cg,CleanCut.cut sg cg,fun q => ⟨?_,?_⟩⟩
  · exact ((qg q).1.trans (tests (F:=F) e q).1.symm).trans (h.2.2.2 q).1
  · exact ((qg q).2.trans (tests (F:=F) e q).2.symm).trans (h.2.2.2 q).2

theorem criterion (e : Same a b) (s : Supply (atPoint P a)) :
    Result P F a b ↔ Cauchy (atPoint P a) :=
  ⟨necessary e,reverse e s⟩

theorem all_ordered (ab : le a b)
    (positive : CutAudit.lt a b → GaugeBar.Bar a b ∧ ReadingLevels.Valid F a b ∧
      EndpointTest.Supplied P a b ∧ LevelPoint.Pointwise P F a b)
    (collapsed : Same a b → Supply (atPoint P a) ∧ Cauchy (atPoint P a)) :
    Result P F a b := by
  by_cases h : a.v*b.d < b.v*a.d
  · obtain ⟨g,d,s,p⟩ := positive h
    exact LevelPoint.reverse h g d s p
  have e : Same a b := anti ab (order h)
  exact reverse e (collapsed e).1 (collapsed e).2

/-- A single signed-derivative entry point. Supply of density readings
    and partition compactness are needed only for positive-width windows. -/
theorem of_signed (ab : le a b) (s : EndpointTest.Supplied P a b)
    (d : LevelSigned.Derivative P F a b)
    (pos : CutAudit.lt a b → GaugeBar.Bar a b ∧ EndpointTest.Supplied F a b) :
    Result P F a b :=
  all_ordered ab
    (fun h => let ⟨bar,t⟩ := pos h
              ⟨bar,LevelSigned.valid d t,s,LevelSigned.pointwise d s⟩)
    (fun _ => ⟨s a (refl _) ab,(LevelSigned.coherent d (refl _) ab).1⟩)

#print axioms of_signed
#print axioms supply_any
#print axioms tests_any
#print axioms criterion
#print axioms all_ordered
#print axioms reading
#print axioms supply
#print axioms tests
#print axioms reverse
end LevelZero
