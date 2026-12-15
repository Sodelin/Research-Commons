import CanonicalSecantAway
set_option autoImplicit false
namespace LocalSecantAdmission
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open AdjacentSplice (Same)
open MovingWindow (Near)
open FiniteIntervalBounds (Bounded)
open FiniteScalarModulus (major major_bounds)
open SignedOrderCore PairArithmetic
variable {a b : Value}

theorem bound {F : Value → Value} (ab : le a b) (c : CompletedPacket.ValueMod F a b) :
    ∃ M : Int, 0<M ∧ ∀ x, InWindow x a b → Bounded M (F x) := by
  obtain ⟨k,hk,f⟩ := c 1 (positive 0)
  obtain ⟨n,e⟩ := oneRep hk
  change k=Int.ofNat n+1 at e
  obtain ⟨N,T,R,h⟩ := FiniteUniformCover.uniform_cover ab n
  let W := fun i => major (F (T i))
  have p := PacketFiniteBound.roster W (fun i => (major_bounds (F (T i))).1) N
  have l := FiniteModulusSum.int_sum (PacketFiniteBound.total W N) 1 p.1 (positive 0)
  refine ⟨_,tri p.1 l.1,fun x hx => ?_⟩
  obtain ⟨i,hi,ai,ib,_,px,qx⟩ := h x hx.1 hx.2
  have t := f (T i) x ⟨ai,ib⟩ hx (e.symm ▸ (show Near (Int.ofNat n+1) (T i) x from ⟨qx.1,px.1⟩))
  exact PacketDiagonalControl.near_bound
    (PacketFiniteBound.weaken (p.2 i hi) (major_bounds (F (T i))).2) ⟨t.2,t.1⟩

theorem control {F : Value → Value} (ab : le a b) (c : CompletedPacket.ValueMod F a b) :
    NamedQuotient.Controlled F a b := by
  obtain ⟨M,hM,bnd⟩ := bound ab c
  refine ⟨⟨M,hM,fun x _ hx _ => bnd x hx⟩,?_⟩
  intro j hj
  obtain ⟨k,hk,t⟩ := c j hj
  exact ⟨k,hk,fun x _ y _ hx _ hy _ e _ => t x y hx hy e⟩

def admission {F D : Value → Value} (ab : le a b)
    (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (dr : ∀ {x y}, Same x y → Same (D x) (D y))
    (cF : CompletedPacket.ValueMod F a b) (cD : CompletedPacket.ValueMod D a b)
    (loc : ∀ j, 0<j → ∃ k : Int, 0<k ∧ ∀ x y, InWindow x a b → InWindow y a b →
      Near k x y → Near j (CanonicalSecant.reading F D x y) (D x)) : WindowPacket.Packet a b :=
  CanonicalSecant.packet fr dr (CanonicalSecantAway.modulus (control ab cF) cD loc)

#print axioms bound
#print axioms control
#print axioms admission
end LocalSecantAdmission
