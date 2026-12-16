import TubeCalculus
import TubeUniform
set_option autoImplicit false
namespace LocalLayerForwardFTC0235
open ModulusZone (Value)
open RelationalTail (Family Cauchy lower_cutoff)
open CutHost (Point rat)
open TubeFTC (NameGraph graph center solid stageLe)
open TubeSlope (slope)
open WindowSlope (le)
open MovingWindow (Near)
open ClosureTag (Inside)
open MixedMesh (stage)
open RateGate (Ready)
open MetricChart (Close)
open RealGrid (guess)
open RealWindow (Span)
open SignedOrderCore (mulPos positive oneRep)

/-- The modulus is only required on one neighborhood of T, and its
    ordinate graph layer can vary with the requested accuracy. -/
def LocalFine (H : NameGraph) (a b : Value) (T : Point) : Prop :=
  ∀ k : Int, 0<k → ∃ j m : Int, 0<j ∧ 0<m ∧
    ∃ p q, T.L p ∧ T.U q ∧
      ∀ x y v w, le a x → le x b → le a y → le y b → le p x → le x q →
        le p y → le y q → graph H j x v → graph H j y w → Near m x y → Near k v w

theorem local_of_fine {H : NameGraph} {a b : Value} {T : Point} (F : TubeUniform.Fine H a b) :
    LocalFine H a b T := by
  intro k K
  obtain ⟨j,m,J,M,U⟩ := F k K
  obtain ⟨p,P⟩ := T.left
  obtain ⟨q,Q⟩ := T.right
  exact ⟨j,m,J,M,p,q,P,Q,fun x y v w ax xb ay yb _ _ _ _ X Y N => U x y v w ax xb ay yb X Y N⟩

theorem cauchy {H : NameGraph} {a b : Value} {T : Point} (F : LocalFine H a b T) :
    Cauchy (center H a b T) := by
  intro k K
  obtain ⟨j,m,J,M,p,q,P,Q,S⟩ := F k K
  obtain ⟨n,N⟩ := oneRep J
  obtain ⟨l,L⟩ := RealGrid.left P
  obtain ⟨r,R⟩ := RealGrid.right Q
  obtain ⟨i,I⟩ := (RealGrid.ready T).2 m M
  let d := max (max n i) (max l r)
  have Hn : n≤d := Nat.le_trans (Nat.le_max_left n i) (Nat.le_max_left ..)
  have Hi : i≤d := Nat.le_trans (Nat.le_max_right n i) (Nat.le_max_left ..)
  have Hl : l≤d := Nat.le_trans (Nat.le_max_left l r) (Nat.le_max_right ..)
  have Hr : r≤d := Nat.le_trans (Nat.le_max_right l r) (Nat.le_max_right ..)
  refine ⟨d,?_⟩
  rintro v w ⟨u,U,x,X,AX,XB,A⟩ ⟨z,Z,y,Y,AY,YB,B⟩
  have wX := lower_cutoff U X
  have wY := lower_cutoff Z Y
  have TX : j≤stage u := N.symm ▸ stageLe (Nat.le_trans Hn U)
  have TY : j≤stage z := N.symm ▸ stageLe (Nat.le_trans Hn Z)
  exact (S _ _ _ _ AX XB AY YB
    (SignedOrderCore.weak (L _ (lower_cutoff Hl wX)))
    (SignedOrderCore.weak (R _ (lower_cutoff Hr wX)))
    (SignedOrderCore.weak (L _ (lower_cutoff Hl wY)))
    (SignedOrderCore.weak (R _ (lower_cutoff Hr wY)))
    (TubeFTC.clip J TX A) (TubeFTC.clip J TY B)
    ⟨I _ _ (lower_cutoff Hi wY) (lower_cutoff Hi wX),I _ _ (lower_cutoff Hi wX) (lower_cutoff Hi wY)⟩).2

private theorem ltLe {x y z : Value} (H : CutAudit.lt x y) (Q : le y z) : CutAudit.lt x z :=
  Int.lt_of_not_ge (fun N => Int.not_le_of_gt H (FamilyFTC.trans Q N))

private theorem leLt {x y z : Value} (H : le x y) (Q : CutAudit.lt y z) : CutAudit.lt x z :=
  Int.lt_of_not_ge (fun N => Int.not_le_of_gt Q (FamilyFTC.trans N H))

/-- Conversely a supplied, Cauchy center implies one narrow graph layer
    on a bracket. In that direction closeness of individual inputs is
    not even used once both belong to the same sufficiently small bracket. -/
theorem local_of_ready {H : NameGraph} {a b : Value} {T : Point}
    (C : Ready (center H a b T)) : LocalFine H a b T := by
  intro k K
  obtain ⟨Z,E⟩ := TubeFTC.actual C
  obtain ⟨_,l,u,L,U,B,_,_⟩ := ClosureTag.exists_estimate Z K
  obtain ⟨j,J,p,q,P,Q,S⟩ := TubeSlope.local_law C E l u L U
  obtain ⟨p',PP,P'⟩ := T.core.left p P
  obtain ⟨q',QQ,Q'⟩ := T.core.right q Q
  refine ⟨j,1,J,positive 0,p',q',P',Q',fun x y v w AX XB AY YB PX XQ PY YQ X Y _ => ?_⟩
  obtain ⟨V1,V2⟩ := S x v AX XB (ltLe PP PX) (leLt XQ QQ) X
  obtain ⟨W1,W2⟩ := S y w AY YB (ltLe PP PY) (leLt YQ QQ) Y
  exact ⟨fun N => B (CutMesh.left K V1 (CutMesh.right K W2 N)),
    fun N => B (CutMesh.left K W1 (CutMesh.right K V2 N))⟩

theorem local_iff {H : NameGraph} {a b : Value} {T : Point}
    (S : RelationalTail.Supply (center H a b T)) :
    LocalFine H a b T ↔ Cauchy (center H a b T) :=
  ⟨cauchy,fun C => local_of_ready ⟨S,C⟩⟩

/-- Only the original accumulated integral must exist globally. Local
    oscillation gives the two-sided, two-point derivative directly
    against the independently read integrand at T. -/
theorem forward {H : NameGraph} {a b : Value} {T : Point}
    (W : Ready (solid H a b (rat a) (rat b))) (I : Inside a b T)
    (F : LocalFine H a b T) :
    Ready (center H a b T) ∧
      ∀ j : Int, 0<j → ∃ r : Int, 0<r ∧ ∀ U V, Span a b U V →
        Close r (guess T) (guess U) → Close r (guess T) (guess V) →
        Close j (center H a b T) (slope H a b U V) ∧
        Close j (center H a b T) (slope H a b V U) := by
  have C := cauchy F
  have S := TubeSlope.centered W.1 I
  refine ⟨⟨S,C⟩,?_⟩
  obtain ⟨Z,E,_,_,D⟩ := TubeSlope.closed_signed W C I
  have A := TubeSlope.cohere C E
  intro j J
  have J2 := mulPos (positive 1) J
  obtain ⟨r,R,Q⟩ := D (2*j) J2
  refine ⟨r,R,fun U V UV X Y => ?_⟩
  have L := NamedContinuity.close_of_agree A J2
  have B := Q U V UV X Y
  exact ⟨NamedContinuity.join (RealGrid.supply Z) L B.2.1,
    NamedContinuity.join (RealGrid.supply Z) L B.2.2.1⟩

#print axioms cauchy
#print axioms local_iff
#print axioms forward
end LocalLayerForwardFTC0235
