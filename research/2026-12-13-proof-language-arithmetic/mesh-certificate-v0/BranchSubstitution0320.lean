import CompletedMeshSeam0320
import ControlledDecreasingSubstitution0315
set_option autoImplicit false
namespace CoefficientPole.BranchSubstitution0320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RationalDensity (Graph)
open RelationalTail (Family Supply Cauchy Upper Lower Late)
open NamedGraph (Agree constant)
open NamedContinuity (Center clip)
open WindowSlope (le)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open CutAudit (lt)
open FreeSeam (Block)
open SignedOrderCore (positive)
open NonlinearJointCompletion0305 (ApproxMap)
open CompletedMeshSeam0320 (readings)
open ParametricMesh0230 (jointRead)
open DelayedApproxAgreement0305 (DelayedNear)
open OrientedCut (reverse neg)
open DerivativeSeriesChart0155 (Chart)
open OrderFreeValueIntegral0255 (integral)
open NamedQuotient (Controlled name)
open ControlledMapOrder0305 (Rate ReverseRate)

def Ordered (rev : Bool) (f : Value → Value) (a b : Value) : Prop :=
  ∀ u v, InWindow u a b → InWindow v a b → lt u v →
    if rev then lt (f v) (f u) else lt (f u) (f v)

def BlockPush (rev : Bool) (f : Value → Value) (ca cb a b c d : Value) (G H : Value → Graph) : Prop :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∃ k : Nat, ∀ x u v w,
    InWindow x ca cb → InWindow u a b → InWindow v a b →
    Block (G x) a b (Int.ofNat k+1) u v w →
    ∃ z, if rev then Block (H (f x)) c d (Int.ofNat n+1) (f v) (f u) z ∧ Near j w (neg z)
      else Block (H (f x)) c d (Int.ofNat n+1) (f u) (f v) z ∧ Near j w z

def target (rev : Bool) (H : Value → Graph) (c d : Value) (X U V : Family) : Family :=
  if rev then reverse (jointRead H c d X V U) else jointRead H c d X U V

private theorem precLe {i j : Nat} (E : i≤j) : Int.ofNat i + 1 ≤ Int.ofNat j + 1 :=
  Int.add_le_add_right (Int.ofNat_le.mpr E) _

/-- The expansion center may live outside the branch. Its rational map
    witness and its compact control remain on the unsplit chart. -/
theorem delayed {rev : Bool} {f : Value → Value} {ca cb a b c d : Value} {G H : Value → Graph}
    {X U V X' U' V' : Family}
    (BX : ∀ x, InWindow x ca cb → InWindow (f x) c d)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d)
    (M : Ordered rev f a b)
    (MX : ApproxMap f ca cb X X') (MU : ApproxMap f a b U U') (MV : ApproxMap f a b V V')
    (P : BlockPush rev f ca cb a b c d G H) :
    DelayedNear (readings G ca cb a b X U V) (target rev H c d X' U' V') := by
  intro j J n
  obtain ⟨k,K⟩ := P j J n
  obtain ⟨kx,KX⟩ := MX n
  obtain ⟨ku,KU⟩ := MU n
  obtain ⟨kv,KV⟩ := MV n
  let p := max k (max kx (max ku kv))
  have KP : k≤p := Nat.le_max_left ..
  have XP : kx≤p := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have UP : ku≤p := Nat.le_trans (Nat.le_max_left ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have VP : kv≤p := Nat.le_trans (Nat.le_max_right ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  refine ⟨p,fun w W => ?_⟩
  obtain ⟨i,I,x,u,v,WX,WU,WV,CX,CU,CV,UV,T⟩ := W
  have source {f : Family} {x : Value} {j : Nat} (JP : j≤p) (C : MetricChart.Close (Int.ofNat i+1) f (constant x)) :
      MetricChart.Close (Int.ofNat j+1) f (constant x) := clip (positive j) (precLe (Nat.le_trans JP I)) C
  obtain ⟨z,Z⟩ := K x u v w WX WU WV (FreeReflection.weaken (positive k) (precLe (Nat.le_trans KP I)) T)
  have U0 := KU u WU (source UP CU)
  have V0 := KV v WV (source VP CV)
  have X0 := KX x WX (source XP CX)
  have J0 := M u v WU WV UV
  cases rev
  · exact ⟨z,⟨n,Nat.le_refl _,f x,f u,f v,BX x WX,B u WU,B v WV,X0,U0,V0,J0,Z.1⟩,Z.2⟩
  · exact ⟨neg z,OrientedCut.late.mpr ⟨z,⟨n,Nat.le_refl _,f x,f v,f u,BX x WX,B v WV,B u WU,
      X0,V0,U0,J0,Z.1⟩,rfl⟩,Z.2⟩

def Separated (rev : Bool) (U V : Family) : Prop :=
  if rev then ∃ w, Upper V w ∧ Lower U w else ∃ w, Upper U w ∧ Lower V w

theorem quotient (p q : Row) (l k : Nat)
    {rev : Bool} {f : Value → Value} {ca cb a b c d : Value} {G : Value → Graph}
    {X U V X' U' V' : Family} {s P N : Int}
    (O : le c d) (C : Chart p q l k c d X' s P N) (HU : Center c d U') (HV : Center c d V')
    (E : Separated rev U' V')
    (BX : ∀ x, InWindow x ca cb → InWindow (f x) c d)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d)
    (M : Ordered rev f a b)
    (MX : ApproxMap f ca cb X X') (MU : ApproxMap f a b U U') (MV : ApproxMap f a b V V')
    (T : BlockPush rev f ca cb a b c d G (ValueJetMeshComparison0245.actualGraph p q l k)) :
    Cauchy (readings G ca cb a b X U V) ∧
      Agree (readings G ca cb a b X U V) (integral p q l k c d X' U' V') := by
  have H := delayed BX B M MX MU MV T
  cases rev
  · obtain ⟨S,C0,_⟩ := CompletedQuotientMesh0245.complete p q l k O C HU HV E
    obtain ⟨RC,RA⟩ := DelayedApproxAgreement0305.complete S C0 H
    have I := OrderFreeValueIntegral0255.agreesOriented p q l k O C HU HV (.forward E)
    exact ⟨RC,NamedGraph.trans S RA ⟨I.2,I.1⟩⟩
  · obtain ⟨S,C0,_⟩ := CompletedQuotientMesh0245.complete p q l k O C HV HU E
    have T0 := OrientedCut.supply S
    obtain ⟨RC,RA⟩ := DelayedApproxAgreement0305.complete T0 (OrientedCut.cauchy C0) H
    have I := OrderFreeValueIntegral0255.agreesOriented p q l k O C HU HV (.backward E)
    exact ⟨RC,NamedGraph.trans T0 RA ⟨I.2,I.1⟩⟩

#print axioms delayed
#print axioms quotient
end CoefficientPole.BranchSubstitution0320
