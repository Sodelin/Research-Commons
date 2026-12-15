import NamedQuotient
import PacketMeshExact
set_option autoImplicit false
namespace PacketValueControl
open ModulusZone (Value)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open WindowPacket (Packet)
open AdjacentSplice (Same delta same_trans)
open MovingWindow (Near atom)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open SignedOrderCore PairArithmetic
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open Spike.Stack (assoc symV)
variable {a b x y : Value}

theorem continuity (p : Packet a b) {M : Int} (hm : 0<M)
    (h : ∀ x y, InWindow x a b → InWindow y a b → Bounded M (p.sec x y)) :
    ∀ j, 0<j → ∃ k : Int, 0<k ∧ ∀ x y, InWindow x a b → InWindow y a b →
      Near k x y → Near j (p.val x) (p.val y) := by
  intro j hj
  exact ⟨j*M,mulPos hj hm,fun x y hx hy e => RateContinuity.pull hj (p.change x y hx hy) (h x y hx hy) e⟩

private theorem neg_bound {M : Int} (h : Bounded M x) : Bounded M (neg x) := by
  obtain ⟨l,r⟩ := h
  dsimp only [WindowSlope.le,MovingWindow.atom] at l r
  dsimp only [Bounded,WindowSlope.le,MovingWindow.atom,OrientedCut.neg]
  rw [RationalProgram.nt M,RationalProgram.nt x.v]
  have t := negOrder l
  rw [RationalProgram.nt M,Int.neg_neg] at t
  exact ⟨negOrder r,t⟩

private theorem area_product (x y z : Value) : Same (area x y z) (mul (add y (neg x)) z) := by
  have e : delta y x = y.v*x.d+(-x.v)*y.d := by
    rw [delta,Int.sub_eq_add_neg,RationalProgram.nt]
  dsimp only [Same,area,mul,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [e]

theorem value_bound (p : Packet a b) (ab : le a b) {M : Int} (hm : 0<M)
    (h : ∀ x y, InWindow x a b → InWindow y a b → Bounded M (p.sec x y)) :
    ∃ R : Int, 0<R ∧ ∀ x, InWindow x a b → Bounded R (p.val x) := by
  obtain ⟨K,hk,bnd⟩ := CubicTiltFTC.major a b
  obtain ⟨C,hc,bv⟩ := FiniteScalarModulus.bounded (p.val a)
  have az : InWindow a a b := ⟨refl _,ab⟩
  have kl := FiniteModulusSum.int_sum K K hk hk
  have hp := mulPos (tri hk kl.1) hm
  refine ⟨(K+K)*M+C,tri hp (FiniteModulusSum.int_sum _ _ hp hc).1,fun x hx => ?_⟩
  have l := bounded_add (bnd x hx) (neg_bound (bnd a az))
  have r := bounded_mul (weak (tri hk kl.1)) (weak hm) l (h a x az hx)
  have f := bounded_add r bv
  have e := same_trans (area_product a x (p.sec a x)).symm (p.change a x az hx)
  have t := GaugeReplay.carryAdd e (show Same (p.val a) (p.val a) from rfl)
  have g : Same (add (add (p.val x) (neg (p.val a))) (p.val a)) (p.val x) := by
    rw [symV (p.val x) (neg (p.val a))]
    have en := Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel (neg (p.val a)) (p.val x)
    rw [OrientedCut.involution] at en
    exact en
  have s := same_trans t g
  exact ⟨GaugeReplay.carryLe rfl s f.1,GaugeReplay.carryLe s rfl f.2⟩

theorem control (p : Packet a b) (ab : le a b) {M : Int} (hm : 0<M)
    (h : ∀ x y, InWindow x a b → InWindow y a b → Bounded M (p.sec x y)) :
    NamedQuotient.Controlled p.val a b := by
  obtain ⟨R,hR,bnd⟩ := value_bound p ab hm h
  refine ⟨⟨R,hR,fun x _ hx _ => bnd x hx⟩,?_⟩
  intro j hj
  obtain ⟨k,hk,q⟩ := continuity p hm h j hj
  exact ⟨k,hk,fun x _ y _ hx _ hy _ e _ => q x y hx hy e⟩

#print axioms continuity
#print axioms value_bound
#print axioms control
end PacketValueControl
