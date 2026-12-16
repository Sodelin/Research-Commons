import NonlinearJointCompletion0305
set_option autoImplicit false
namespace CoefficientPole.DecreasingJointCompletion0315
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open RelationalTail (Family Supply Cauchy Upper Lower)
open NamedGraph (constant Agree)
open NamedContinuity (Center clip)
open WindowSlope (le)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open CutAudit (lt)
open FreeSeam (Block)
open ParametricMesh0230 (jointRead)
open SignedOrderCore (positive)
open DelayedApproxAgreement0305 (DelayedNear)
open NonlinearJointCompletion0305 (ApproxMap)
open OrientedCut (reverse neg)

def BlockPush (f : Value → Value) (a b c d : Value) (G H : Value → Graph) : Prop :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∃ k : Nat, ∀ x u v w,
    InWindow x a b → InWindow u a b → InWindow v a b →
    Block (G x) a b (Int.ofNat k+1) u v w →
    ∃ z, Block (H (f x)) c d (Int.ofNat n+1) (f v) (f u) z ∧ Near j w (neg z)

private theorem precLe {i j : Nat} (E : i≤j) : Int.ofNat i + 1 ≤ Int.ofNat j + 1 :=
  Int.add_le_add_right (Int.ofNat_le.mpr E) _

/-- A decreasing coordinate map only reverses the target geometry.
    Reflect the completed target mesh, preserving the same source sign. -/
theorem delayed {f : Value → Value} {a b c d : Value} {G H : Value → Graph}
    {X U V X' U' V' : Family}
    (B : ∀ x, InWindow x a b → InWindow (f x) c d)
    (M : ∀ u v, InWindow u a b → InWindow v a b → lt u v → lt (f v) (f u))
    (MX : ApproxMap f a b X X') (MU : ApproxMap f a b U U') (MV : ApproxMap f a b V V')
    (P : BlockPush f a b c d G H) :
    DelayedNear (jointRead G a b X U V) (reverse (jointRead H c d X' V' U')) := by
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
  obtain ⟨x,u,v,WX,WU,WV,CX,CU,CV,UV,T⟩ := (ParametricMesh0230.late G).mp W
  obtain ⟨z,Z,E⟩ := K x u v w WX WU WV (FreeReflection.weaken (positive k) (precLe KP) T)
  exact ⟨neg z,OrientedCut.late.mpr ⟨z,⟨n,Nat.le_refl _,f x,f v,f u,B x WX,B v WV,B u WU,
    KX x WX (clip (positive kx) (precLe XP) CX),
    KV v WV (clip (positive kv) (precLe VP) CV),
    KU u WU (clip (positive ku) (precLe UP) CU),M u v WU WV UV,Z⟩,rfl⟩,E⟩

theorem complete {f : Value → Value} {a b c d : Value} {G H : Value → Graph}
    {X U V X' U' V' : Family}
    (B : ∀ x, InWindow x a b → InWindow (f x) c d)
    (M : ∀ u v, InWindow u a b → InWindow v a b → lt u v → lt (f v) (f u))
    (MX : ApproxMap f a b X X') (MU : ApproxMap f a b U U') (MV : ApproxMap f a b V V')
    (P : BlockPush f a b c d G H) (SG : Supply (jointRead H c d X' V' U'))
    (CG : Cauchy (jointRead H c d X' V' U')) :
    Cauchy (jointRead G a b X U V) ∧
      Agree (jointRead G a b X U V) (reverse (jointRead H c d X' V' U')) :=
  DelayedApproxAgreement0305.complete (OrientedCut.supply SG) (OrientedCut.cauchy CG)
    (delayed B M MX MU MV P)

theorem quotient (p q : MasonGeneralRationalABC.Row) (l k : Nat)
    {f : Value → Value} {a b c d : Value} {G : Value → Graph} {X U V X' U' V' : Family} {s P N : Int}
    (O : le a b) (O' : le c d) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : DerivativeSeriesChart0155.Chart p q l k c d X' s P N) (HU' : Center c d U') (HV' : Center c d V')
    (E : ∃ w, Upper U w ∧ Lower V w) (E' : ∃ w, Upper V' w ∧ Lower U' w)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d)
    (M : ∀ u v, InWindow u a b → InWindow v a b → lt u v → lt (f v) (f u))
    (MX : ApproxMap f a b X X') (MU : ApproxMap f a b U U') (MV : ApproxMap f a b V V')
    (D : ∀ x, Dense (G x) a b) (T : BlockPush f a b c d G (ValueJetMeshComparison0245.actualGraph p q l k)) :
    let F := jointRead G a b X U V
    Supply F ∧ Cauchy F ∧ Agree F (OrderFreeValueIntegral0255.integral p q l k c d X' U' V') := by
  obtain ⟨SG,CG,_⟩ := CompletedQuotientMesh0245.complete p q l k O' C HV' HU' E'
  obtain ⟨CF,R⟩ := complete B M MX MU MV T SG CG
  have S := OrderFreeValueIntegral0255.agreesOriented p q l k O' C HU' HV' (.backward E')
  exact ⟨ParametricMesh0230.supply G O HX HU HV D E,CF,NamedGraph.trans (OrientedCut.supply SG) R ⟨S.2,S.1⟩⟩

#print axioms delayed
#print axioms complete
#print axioms quotient
end CoefficientPole.DecreasingJointCompletion0315
