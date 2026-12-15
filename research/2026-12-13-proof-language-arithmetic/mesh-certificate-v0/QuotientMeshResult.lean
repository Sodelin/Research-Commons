import PacketMeshExact
set_option autoImplicit false
namespace QuotientMeshResult
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Below lower_cutoff Late)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic
open WindowOscillation (InWindow)
open RationalProgram (Away)
open FiniteHornerModulus (eval)
open MovingWindow (Near)
open MixedMesh (stage)
open AdjacentSplice (Same)
variable {a b : Value} {n : Int}

private theorem cofinal {k : Int} (hk : 0<k) :
    ∃ i : Nat, ∀ j : Nat, i≤j → k≤stage j := by
  obtain ⟨i,e⟩ := oneRep hk
  change k=stage i at e
  refine ⟨i,fun j h => ?_⟩
  rw [e]
  apply orderJoin _ (refl _)
  induction h with
  | refl => exact refl _
  | @step j _ ih =>
    have t := orderJoin ih (weak (show (0:Int)<1 from positive 0))
    rw [Int.add_zero] at t
    exact t

theorem base (p : WindowPacket.Packet a b) :
    Agree (MixedMesh.base (WindowPacket.G p) a b) (constant (PacketMeshExact.increment p a b)) := by
  have near (k : Int) (hk : 0<k) : ∃ i, ∀ v, Late (MixedMesh.base (WindowPacket.G p) a b) i v →
      Near k v (PacketMeshExact.increment p a b) := by
    obtain ⟨e,he,q⟩ := PacketMeshExact.uniform p k hk
    obtain ⟨i,m⟩ := cofinal he
    exact ⟨i,fun v ⟨j,ij,r⟩ => q _ (m j ij) a b v (refl _) (refl _) r⟩
  constructor <;> intro k hk <;> obtain ⟨i,f⟩ := near k hk
  · refine ⟨i,fun x y hx hy => ?_⟩
    obtain ⟨_,_,eq⟩ := hy
    change y=PacketMeshExact.increment p a b at eq
    rw [eq]
    exact (f x hx).2
  refine ⟨i,fun x y hx hy => ?_⟩
  obtain ⟨_,_,eq⟩ := hx
  change x=PacketMeshExact.increment p a b at eq
  rw [eq]
  exact (f y hy).1

theorem ordinary (p : WindowPacket.Packet a b) :
    Agree (OrdinaryTag.ordinary (WindowPacket.G p) a b) (constant (PacketMeshExact.increment p a b)) :=
  let e := base p
  ⟨fun k hk => let ⟨i,f⟩ := e.1 k hk; ⟨i,fun x y h g => f x y (OrdinaryTag.include_late h) g⟩,
   fun k hk => let ⟨i,f⟩ := e.2 k hk; ⟨i,fun x y h g => f x y h (OrdinaryTag.include_late g)⟩⟩

theorem samples (cs ds : List Value) (n : Int) :
    RationalProgram.Samples (QuotientPacket.slope cs ds) a b (QuotientRuleProgram.formula cs ds n) :=
  ⟨fun x _ _ ax xb h g => ⟨x,QuotientPacket.divided cs ds x x,ax,xb,h,g,rfl⟩,
   fun x y _ h => (QuotientRuleProgram.graph cs ds n x y).mp h⟩

theorem result (cs ds : List Value) (ab : lt a b) (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (eval x ds)) :
    RationalProgram.Result (QuotientPacket.slope cs ds) a b :=
  RationalProgram.arbitrary ab (samples cs ds n) (QuotientRuleProgram.safe cs ds hn h)

#print axioms base
#print axioms ordinary
#print axioms samples
#print axioms result
end QuotientMeshResult
