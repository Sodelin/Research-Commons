import LogBracketValue0345
set_option autoImplicit false
set_option linter.unusedVariables false
namespace CoefficientPole.ExpRepresented0350
open ModulusZone (Value)
open CutHost (Point rat)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open WindowOscillation (InWindow)
open NamedGraph (Agree constant)
open RelationalTail (Lower Upper)
open ReciprocalIntegrable0335 (graph)
open IntrinsicDirectedAnchor (intrinsic)
open LogPositivity0335 (interval)

abbrev one : Value := atom 1

/-- Source tests need only hold on the finite rational inverse chart. -/
structure LocalTests (h l r : Value) (X : Point) : Prop where
  left : X.L l
  right : X.U r
  below : ∀ x, InWindow x l r → X.L x → Upper (interval one x) h
  above : ∀ x, InWindow x l r → X.U x → Lower (interval one x) h

theorem inside {a b h l r : Value} {X : Point}
    (AL : le a l) (RB : le r b) (T : LocalTests h l r X) : Inside a b X :=
  ⟨fun _ H => CutAudit.down X.core (Int.le_of_lt (TubePatch.smaller H AL)) T.left,
   fun _ H => CutAudit.up X.core (Int.le_of_lt (TubePatch.larger RB H)) T.right⟩

theorem globalBelow {h l r : Value} {X : Point} (OL : lt one l) (LR : lt l r)
    (T : LocalTests h l r X) {x : Value} (OX : lt one x) (XL : X.L x) :
    Upper (interval one x) h := by
  have XR := Int.le_of_lt (CutAudit.separated X.core XL T.right)
  by_cases P : le l x
  · exact T.below x ⟨P,XR⟩ XL
  · exact LogOrder0340.propagateUpper OX (Int.lt_of_not_ge P)
      (T.below l ⟨Int.le_refl _,Int.le_of_lt LR⟩ T.left)

theorem globalAbove {h l r : Value} {X : Point} (OL : lt one l) (LR : lt l r)
    (T : LocalTests h l r X) {x : Value} (XU : X.U x) :
    Lower (interval one x) h := by
  have LX := Int.le_of_lt (CutAudit.separated X.core T.left XU)
  by_cases P : le x r
  · exact T.above x ⟨LX,P⟩ XU
  · exact LogOrder0340.propagateLower (TubePatch.smaller OL (Int.le_of_lt LR))
      (Int.lt_of_not_ge P) (T.above r ⟨Int.le_of_lt LR,Int.le_refl _⟩ T.right)

theorem brackets {b h l r : Value} {X : Point} (OL : lt one l) (LR : lt l r)
    (RB : le r b) (T : LocalTests h l r X) :
    LogBracketValue0345.HeightBrackets one b h X :=
  LogBracketValue0345.fromCuts OL RB T.left T.right
    (fun _ => globalBelow OL LR T) (fun _ _ => globalAbove OL LR T)

theorem exactOn {a b h l r : Value} {X : Point} (A : 0<a.v) (AB : lt a b)
    (AO : le a one) (OL : lt one l) (LR : lt l r) (RB : le r b)
    (HO : Inside a b (rat one)) (HX : Inside a b X) (T : LocalTests h l r X) :
    Agree (intrinsic graph HO HX) (constant h) :=
  LogBracketValue0345.agrees A AB AO HO HX (brackets OL LR RB T)

def homeOrigin {l r : Value} (OL : lt one l) (LR : lt l r) : Inside one r (rat one) :=
  ChartFreeDirectedFTC.inside_rat (Int.le_refl _) (Int.le_of_lt (TubePatch.smaller OL (Int.le_of_lt LR)))

/-- The completed inverse has the actual represented height h on its
    own chart, even though its definition uses only rational cut tests. -/
theorem exact {h l r : Value} {X : Point} (OL : lt one l) (LR : lt l r) (T : LocalTests h l r X) :
    Agree (intrinsic graph (homeOrigin OL LR) (inside (Int.le_of_lt OL) (Int.le_refl _) T)) (constant h) :=
  exactOn (by decide : 0<one.v) (TubePatch.smaller OL (Int.le_of_lt LR))
    (Int.le_refl _) OL LR (Int.le_refl _) (homeOrigin OL LR) _ T

/-- A represented point solves this inverse condition uniquely even if
    constructed by a different scheme or with a different cut witness. -/
theorem uniqueOn {a b h l r : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (AO : le a one) (OL : lt one l) (LR : lt l r) (RB : le r b)
    (HO : Inside a b (rat one)) (HX : Inside a b X) (HY : Inside a b Y)
    (T : LocalTests h l r X) (E : Agree (intrinsic graph HO HY) (constant h)) : CutHost.Same X Y :=
  LogBracketValue0345.unique A AB AO HO HX HY (brackets OL LR RB T) E

/-- Bracket choice is semantically immaterial. The common chart is
    selected by rational order, not supplied by the caller. -/
theorem sameAcrossBrackets {h l r l' r' : Value} {X Y : Point}
    (OL : lt one l) (LR : lt l r) (OL' : lt one l') (LR' : lt l' r')
    (TX : LocalTests h l r X) (TY : LocalTests h l' r' Y) : CutHost.Same X Y := by
  have H : ∃ b, le r b ∧ le r' b := by
    by_cases O : le r r'
    · exact ⟨r',O,Int.le_refl _⟩
    · exact ⟨r,Int.le_refl _,Int.le_of_lt (Int.lt_of_not_ge O)⟩
  obtain ⟨b,RB,RB'⟩ := H
  have AB := TubePatch.smaller (TubePatch.smaller OL (Int.le_of_lt LR)) RB
  let HO := ChartFreeDirectedFTC.inside_rat (Int.le_refl (one.v*one.d)) (Int.le_of_lt AB)
  let HX := inside (Int.le_of_lt OL) RB TX
  let HY := inside (Int.le_of_lt OL') RB' TY
  have EY := exactOn (by decide : 0<one.v) AB (Int.le_refl _) OL' LR' RB' HO HY TY
  exact uniqueOn (by decide : 0<one.v) AB (Int.le_refl _) OL LR RB HO HX HY TX EY

#print axioms sameAcrossBrackets
#print axioms inside
#print axioms globalBelow
#print axioms globalAbove
#print axioms brackets
#print axioms exact
#print axioms uniqueOn
end CoefficientPole.ExpRepresented0350
