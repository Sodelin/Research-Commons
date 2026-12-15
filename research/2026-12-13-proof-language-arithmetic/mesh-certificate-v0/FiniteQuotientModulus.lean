import HornerPacket
import WindowPacket
set_option autoImplicit false
namespace FiniteQuotientModulus
open ModulusZone (Value)
open WindowOscillation (InWindow)
open WindowPacket (Mod)
open MovingWindow (Near)
open FiniteIntervalBounds (Bounded bounded_mul bounded_add)
open FiniteProductModulus (bounded_product_near)
open FiniteHornerModulus (eval enclosure meter enclosure_pos encloses continuity)
open FiniteHornerSecant (secant)
open FiniteModulusSum (int_sum monotone)
open SignedOrderCore PairArithmetic
open RationalProgram (Away inv inv_near inv_box)
open EndpointMotion (add)
open RealLinear (mul)
open OrientedCut (neg)
variable {a b : Value}

structure Control (F : Value → Value → Value) (a b : Value) : Prop where
  bound : ∃ R : Int, 0<R ∧ ∀ x y, InWindow x a b → InWindow y a b → Bounded R (F x y)
  near : ∀ j : Int, 0<j → ∃ i : Int, 0<i ∧ Mod F a b j i

theorem Control.product {F G : Value → Value → Value} (f : Control F a b) (g : Control G a b) :
    Control (fun x y => mul (F x y) (G x y)) a b := by
  obtain ⟨M,hm,bf⟩ := f.bound
  obtain ⟨N,hn,bg⟩ := g.bound
  refine ⟨⟨M*N,mulPos hm hn,fun x y hx hy => bounded_mul (weak hm) (weak hn) (bf x y hx hy) (bg x y hx hy)⟩,?_⟩
  intro j hj
  obtain ⟨i,hi,p⟩ := f.near ((2*j)*N) (mulPos (mulPos (positive 1) hj) hn)
  obtain ⟨k,hk,q⟩ := g.near ((2*j)*M) (mulPos (mulPos (positive 1) hj) hm)
  have order := int_sum i k hi hk
  exact ⟨i+k,tri hi order.1,fun x y u v hx hy hu hv e d =>
    bounded_product_near hj (bf u v hu hv) (bg x y hx hy)
      (p x y u v hx hy hu hv (monotone hi order.1 e) (monotone hi order.1 d))
      (q x y u v hx hy hu hv (monotone hk order.2 e) (monotone hk order.2 d))⟩

theorem Control.sum {F G : Value → Value → Value} (f : Control F a b) (g : Control G a b) :
    Control (fun x y => add (F x y) (G x y)) a b := by
  obtain ⟨M,hm,bf⟩ := f.bound
  obtain ⟨N,hn,bg⟩ := g.bound
  refine ⟨⟨M+N,tri hm (int_sum M N hm hn).1,fun x y hx hy => bounded_add (bf x y hx hy) (bg x y hx hy)⟩,?_⟩
  intro j hj
  have h2 := mulPos (positive 1) hj
  obtain ⟨i,hi,p⟩ := f.near (2*j) h2
  obtain ⟨k,hk,q⟩ := g.near (2*j) h2
  have order := int_sum i k hi hk
  refine ⟨i+k,tri hi order.1,fun x y u v hx hy hu hv e d => ?_⟩
  have l := p x y u v hx hy hu hv (monotone hi order.1 e) (monotone hi order.1 d)
  have r := q x y u v hx hy hu hv (monotone hk order.2 e) (monotone hk order.2 d)
  exact ⟨CircleCompletion.joinNear l.1 r.1,CircleCompletion.joinNear l.2 r.2⟩

theorem Control.flip {F : Value → Value → Value} (f : Control F a b) :
    Control (fun x y => F y x) a b := by
  obtain ⟨M,hm,bf⟩ := f.bound
  refine ⟨⟨M,hm,fun x y hx hy => bf y x hy hx⟩,?_⟩
  intro j hj
  obtain ⟨i,hi,p⟩ := f.near j hj
  exact ⟨i,hi,fun x y u v hx hy hu hv e d => p y x v u hy hx hv hu d e⟩

theorem horner (cs : List Value) : Control (fun x _ => eval x cs) a b := by
  obtain ⟨M,hm,bnd⟩ := CubicTiltFTC.major a b
  refine ⟨⟨_,enclosure_pos hm cs,fun x _ hx _ => encloses hm (bnd x hx) cs⟩,?_⟩
  intro j hj
  obtain ⟨hp,p⟩ := continuity hm cs hj
  exact ⟨_,hp,fun x _ u _ hx _ hu _ e _ => p x u (bnd x hx) (bnd u hu) e⟩

theorem horner_secant (cs : List Value) : Control (fun x y => secant x y cs) a b := by
  obtain ⟨M,hm,bnd⟩ := CubicTiltFTC.major a b
  refine ⟨⟨_,HornerPacket.radius_pos hm cs,fun x y hx hy =>
    HornerPacket.bound hm (bnd x hx) (bnd y hy) cs⟩,?_⟩
  intro j hj
  obtain ⟨hp,p⟩ := HornerPacket.joint hm cs hj
  exact ⟨_,hp,fun x y u v hx hy hu hv => p x y u v (bnd x hx) (bnd y hy) (bnd u hu) (bnd v hv)⟩

theorem guarded_inverse (ds : List Value) {n : Int} (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (eval x ds)) :
    Control (fun x _ => inv (eval x ds)) a b := by
  refine ⟨⟨n,hn,fun x _ hx _ => inv_box hn (h x hx)⟩,?_⟩
  intro j hj
  obtain ⟨i,hi,p⟩ := (horner ds (a:=a) (b:=b)).near (j*(n*n)) (mulPos hj (mulPos hn hn))
  exact ⟨i,hi,fun x y u v hx hy hu hv e d => inv_near hn (h x hx) (h u hu) (p x y u v hx hy hu hv e d)⟩

theorem Control.reflect {F : Value → Value → Value} (f : Control F a b) :
    Control (fun x y => neg (F x y)) a b := by
  obtain ⟨M,hm,bf⟩ := f.bound
  refine ⟨⟨M,hm,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨l,r⟩ := bf x y hx hy
    dsimp only [WindowSlope.le,MovingWindow.atom] at l r
    dsimp only [Bounded,WindowSlope.le,MovingWindow.atom,OrientedCut.neg]
    have e (u v : Int) : (-u)*v = -(u*v) := by
      rw [timesComm (-u) v,timesNeg,timesComm v u]
    rw [e M,e (F x y).v]
    have z := negOrder l
    rw [e M,Int.neg_neg] at z
    exact ⟨negOrder r,z⟩
  · intro j hj
    obtain ⟨i,hi,p⟩ := f.near j hj
    refine ⟨i,hi,fun x y u v hx hy hu hv e d => ?_⟩
    obtain ⟨l,r⟩ := p x y u v hx hy hu hv e d
    exact ⟨fun s => r (OrientedCut.reflected.mp s),fun s => l (OrientedCut.reflected.mp s)⟩

theorem modulus (cs ds : List Value) {n : Int} (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (eval x ds)) (j : Int) (hj : 0<j) :
    ∃ m : Nat, Mod (fun x y => add (mul (secant x y cs) (inv (eval x ds)))
      (mul (eval y cs) (mul (secant x y ds) (WindowPacket.sec (eval x ds) (eval y ds))))) a b j (Int.ofNat m+1) := by
  have iv := guarded_inverse ds hn h
  have t := ((horner_secant cs).product iv).sum
    ((horner cs).flip.product ((horner_secant ds).product ((iv.product iv.flip).reflect)))
  obtain ⟨i,hi,p⟩ := t.near j hj
  obtain ⟨m,e⟩ := oneRep hi
  change i = Int.ofNat m+1 at e
  exact ⟨m,e ▸ p⟩

#print axioms Control.product
#print axioms Control.sum
#print axioms Control.reflect
#print axioms guarded_inverse
#print axioms modulus
end FiniteQuotientModulus
