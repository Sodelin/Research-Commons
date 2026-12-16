import ReciprocalOrder0330
import JointAffineMesh0300
import JointAffineMeshPull0300
import IntrinsicAffinePull
import ReciprocalIntegrable0335
set_option autoImplicit false
set_option linter.unusedVariables false
namespace CoefficientPole.ReciprocalScale0335
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open RationalProgram (inv)
open MovingWindow (atom)
open EndpointMotion (add)
open PolynomialAffineCompiler (affine)
open FreeSeam (Block)
open AffineTaggedTransport (Matches FineMap)
open AffineBlockPullback0255 (MatchesBack)
open AffineBlockTransport0255 (preimage)
open RelationalTail (Family)
local notation "M" => RealLinear.mul

def graph (t w : Value) : Prop := Same (inv t) w

theorem scaleMul (c x : Value) (C : 0<c.v) :
    Same (inv x) (M (inv (M x c)) c) := by
  by_cases XP : 0<x.v
  · rw [ReciprocalOrder0330.invPos XP,ReciprocalOrder0330.invPos
      (show 0<(M x c).v from Int.mul_pos XP C)]
    simp only [Same,RealLinear.mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  · by_cases XN : x.v<0
    · have CN : (M x c).v<0 := Int.mul_neg_of_neg_of_pos XN C
      have AX : 0< -x.v := Int.neg_pos_of_neg XN
      have AC : 0< -(M x c).v := Int.neg_pos_of_neg CN
      unfold inv
      rw [dif_neg XP,dif_pos AX,dif_neg (Int.not_lt.mpr (Int.le_of_lt CN)),dif_pos AC]
      simp only [Same,RealLinear.mul,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_comm,
        Int.mul_assoc,Int.mul_left_comm]
    · have Z : x.v=0 := Int.le_antisymm (Int.le_of_not_gt XP) (Int.le_of_not_gt XN)
      have CZ : (M x c).v=0 := by simp only [RealLinear.mul,Z,Int.zero_mul]
      unfold inv
      rw [dif_neg XP,dif_neg (by simp only [Z,Int.neg_zero,Int.lt_irrefl,not_false_eq_true]),
        dif_neg (by simp only [CZ,Int.lt_irrefl,not_false_eq_true]),
        dif_neg (by simp only [CZ,Int.neg_zero,Int.lt_irrefl,not_false_eq_true])]
      simp only [Same,RealLinear.mul,atom,Int.zero_mul]

theorem scaleAffine (c x : Value) (C : 0<c.v) :
    Same (inv x) (M (inv (affine (atom 0) c x)) c) := by
  have E : Same (M x c) (affine (atom 0) c x) := by
    rw [affine,Spike.Stack.ze]
    rfl
  exact same_trans (scaleMul c x C) (CubicTiltFTC.prod (WindowPacket.inv_same E) rfl)

theorem matchForward (c : Value) (C : 0<c.v) : Matches (atom 0) c graph graph :=
  fun t w H => ⟨_,rfl,same_trans H.symm (scaleAffine c t C)⟩

theorem matchesBack (c : Value) (C : 0<c.v) : MatchesBack (atom 0) c graph graph :=
  fun x y v E Y => ⟨inv x,rfl,same_trans (scaleAffine c x C)
    (CubicTiltFTC.prod (same_trans (WindowPacket.inv_same E) Y) rfl)⟩

theorem push (c : Value) (C : 0<c.v) {a b u v w : Value} {i j : Int}
    (I : 0<i) (F : FineMap (atom 0) c i j) (B : Block graph a b i u v w) :
    ∃ z, Block graph (affine (atom 0) c a) (affine (atom 0) c b) j
      (affine (atom 0) c u) (affine (atom 0) c v) z ∧ Same w z :=
  AffineBlockTransport0255.push (matchForward c C) C I F B

theorem pull (c : Value) (C : 0<c.v) {a b u v w : Value} {i j : Int}
    (J : 0<j) (F : ∀ y z, MovingWindow.Near j y z →
      MovingWindow.Near i (preimage (atom 0) c y) (preimage (atom 0) c z))
    (B : Block graph (affine (atom 0) c a) (affine (atom 0) c b) j
      (affine (atom 0) c u) (affine (atom 0) c v) w) :
    ∃ z, Block graph a b i u v z ∧ Same z w :=
  AffineBlockPullback0255.pull (matchesBack c C) C J F B

theorem aliasMatch (c : Value) (C : 0<c.v) :
    AffineSaturatedTransport.AliasMatches (atom 0) c graph graph :=
  fun x w H =>
    let ⟨z,G,T⟩ := matchForward c C x w H
    ⟨z,affine (atom 0) c x,G,rfl,T⟩

/-- Scale both endpoints, including independent completed names and
    any orientation. Positive scale is all that is required. -/
theorem intrinsic (c : Value) (C : 0<c.v) {a b : Value}
    (A : 0<a.v) (AB : CutAudit.lt a b)
    {X Y : CutHost.Point} (HX : ClosureTag.Inside a b X) (HY : ClosureTag.Inside a b Y) :
    NamedGraph.Agree (IntrinsicDirectedAnchor.intrinsic graph HX HY)
      (IntrinsicDirectedAnchor.intrinsic graph
        ((AffineOrderIsomorphism.inside_pos (r:=atom 0) a b X C).mpr HX)
        ((AffineOrderIsomorphism.inside_pos (r:=atom 0) a b Y C).mpr HY)) := by
  have A' : 0<(affine (atom 0) c a).v := by
    rw [affine,Spike.Stack.ze]
    exact Int.mul_pos A C
  have AB' := PolynomialPointSubstitution.rational_pos (r:=atom 0) AB C
  exact (IntrinsicAffinePull.matched_pos (aliasMatch c C) C (ReciprocalIntegrable0335.ready A AB).1
    (ReciprocalIntegrable0335.integrable A' AB') HX HY).2

/-- Multiplicative tagging by reciprocal weight. Ordinary tag ordinates
    are not assumed unique or normalized. -/
def weight (G : Value → Value → Prop) (t w : Value) : Prop :=
  ∃ g, G t g ∧ Same (M g (inv t)) w

theorem weightedMatchForward {G H : Value → Value → Prop} (c : Value) (C : 0<c.v)
    (T : ∀ t g, G t g → ∃ h, H (affine (atom 0) c t) h ∧ Same g h) :
    Matches (atom 0) c (weight G) (weight H) := by
  rintro t w ⟨g,Gg,Gw⟩
  obtain ⟨h,Hh,S⟩ := T t g Gg
  let e := inv (affine (atom 0) c t)
  have E : Same (M h (M e c)) (M (M h e) c) := by
    simp only [Same,RealLinear.mul,Int.mul_assoc]
  exact ⟨_,⟨h,Hh,rfl⟩,same_trans Gw.symm
    (same_trans (CubicTiltFTC.prod S (scaleAffine c t C)) E)⟩

theorem weightedMatchesBack {G H : Value → Value → Prop} (c : Value) (C : 0<c.v)
    (T : ∀ t u h, Same (affine (atom 0) c t) u → H u h → ∃ g, G t g ∧ Same g h) :
    MatchesBack (atom 0) c (weight G) (weight H) := by
  rintro t u w U ⟨h,Hh,Hw⟩
  obtain ⟨g,Gg,S⟩ := T t u h U Hh
  let e := inv u
  have I : Same (inv t) (M e c) := same_trans (scaleAffine c t C)
    (CubicTiltFTC.prod (WindowPacket.inv_same U) rfl)
  have E : Same (M h (M e c)) (M (M h e) c) := by
    simp only [Same,RealLinear.mul,Int.mul_assoc]
  exact ⟨_,⟨g,Gg,rfl⟩,same_trans (CubicTiltFTC.prod S I)
    (same_trans E (CubicTiltFTC.prod Hw rfl))⟩

theorem pushCofinal (c : Value) (C : 0<c.v) {a b : Value} {X U V : Family} :
    ∀ n : Nat, ∃ d : Nat, ∀ z,
      RelationalTail.Late (JointAffineMesh0300.readings (fun _ => graph) a b X U V) d z →
      ∃ w, RelationalTail.Late (JointAffineMesh0300.readings (fun _ => graph)
        (affine (atom 0) c a) (affine (atom 0) c b)
        (JointAffineMesh0300.mapped (atom 0) c X) (JointAffineMesh0300.mapped (atom 0) c U)
        (JointAffineMesh0300.mapped (atom 0) c V)) n w ∧ Same z w :=
  JointAffineMesh0300.pushCofinal C (fun _ => matchForward c C)

theorem pullCofinal (c : Value) (C : 0<c.v) {a b : Value} {X U V : Family} :
    ∀ n : Nat, ∃ d : Nat, ∀ w, RelationalTail.Late (JointAffineMesh0300.readings (fun _ => graph)
        (affine (atom 0) c a) (affine (atom 0) c b)
        (JointAffineMesh0300.mapped (atom 0) c X) (JointAffineMesh0300.mapped (atom 0) c U)
        (JointAffineMesh0300.mapped (atom 0) c V)) d w →
      ∃ z, RelationalTail.Late (JointAffineMesh0300.readings (fun _ => graph) a b X U V) n z ∧ Same z w :=
  JointAffineMeshPull0300.pullCofinal C (fun _ _ _ => matchesBack c C)

#print axioms weightedMatchForward
#print axioms weightedMatchesBack
#print axioms pushCofinal
#print axioms pullCofinal

#print axioms intrinsic
#print axioms scaleMul
#print axioms scaleAffine
#print axioms matchesBack
#print axioms push
#print axioms pull
end CoefficientPole.ReciprocalScale0335
