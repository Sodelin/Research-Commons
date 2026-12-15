import PolynomialPacket
import FiniteHornerSecant
set_option autoImplicit false
namespace HornerPacket
open ModulusZone (Value)
open MovingWindow (Near atom)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open FiniteHornerModulus (eval enclosure meter enclosure_pos encloses continuity)
open FiniteHornerSecant (secant)
open FiniteModulusSum (int_sum monotone)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
open PolynomialPacket (Packet P G Mod)
open WindowSlope (le)

def radius (M : Int) : List Value → Int
  | [] => 1
  | _::t => enclosure M t + M*radius M t

def precision (M : Int) : List Value → Int → Int
  | [],_ => 1
  | _::t,j =>
      meter M t (2*j) + ((2*(2*j))*radius M t + precision M t ((2*(2*j))*M))

theorem radius_pos {M : Int} (hm : 0<M) (cs : List Value) : 0<radius M cs := by
  induction cs with
  | nil => exact positive 0
  | cons _ t ih =>
    have h := enclosure_pos hm t
    exact tri h (int_sum _ _ h (mulPos hm ih)).1

theorem bound {M : Int} (hm : 0<M) {x y : Value} (hx : Bounded M x) (hy : Bounded M y)
    (cs : List Value) : Bounded (radius M cs) (secant x y cs) := by
  induction cs with
  | nil => exact (FiniteScalarModulus.major_bounds (atom 0)).2
  | cons _ t ih =>
    exact bounded_add (encloses hm hx t) (bounded_mul (weak hm) (weak (radius_pos hm t)) hy ih)

theorem joint {M : Int} (hm : 0<M) (cs : List Value) {j : Int} (hj : 0<j) :
    0<precision M cs j ∧ ∀ x y u v, Bounded M x → Bounded M y → Bounded M u → Bounded M v →
    Near (precision M cs j) x u → Near (precision M cs j) y v →
    Near j (secant x y cs) (secant u v cs) := by
  induction cs generalizing j with
  | nil =>
    have no : ¬RelationalTail.Sep j (atom 0) (atom 0) := fun e =>
      noLt (refl _) (RelationalTail.pos hj e)
    exact ⟨positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨no,no⟩⟩
  | cons _ t ih =>
    have h2 : 0<2*j := mulPos (positive 1) hj
    have h4 : 0<2*(2*j) := mulPos (positive 1) h2
    obtain ⟨ha,f⟩ := continuity hm t h2
    have hb := mulPos h4 (radius_pos hm t)
    obtain ⟨hc,g⟩ := ih (mulPos h4 hm)
    have bc := int_sum _ _ hb hc
    have abc := int_sum _ _ ha (tri hb bc.1)
    refine ⟨tri ha abc.1,?_⟩
    intro x y u v hx hy hu hv e d
    have l := f x u hx hu (monotone ha abc.1 e)
    have k := g x y u v hx hy hu hv (monotone hc (tri bc.2 abc.2) e)
      (monotone hc (tri bc.2 abc.2) d)
    have r := FiniteProductModulus.bounded_product_near h2 hv (bound hm hx hy t)
      (monotone hb (tri bc.1 abc.2) d) k
    exact ⟨CircleCompletion.joinNear l.1 r.1,CircleCompletion.joinNear l.2 r.2⟩

theorem modulus (cs : List Value) (a b : Value) (j : Int) (hj : 0<j) :
    ∃ m : Nat, Mod (fun x y => secant x y cs) a b j (Int.ofNat m+1) := by
  obtain ⟨M,hm,bnd⟩ := CubicTiltFTC.major a b
  obtain ⟨hp,f⟩ := joint hm cs hj
  obtain ⟨m,e⟩ := oneRep hp
  change precision M cs j=Int.ofNat m+1 at e
  refine ⟨m,?_⟩
  rw [←e]
  exact fun x y u v hx hy hu hv => f x y u v (bnd _ hx) (bnd _ hy) (bnd _ hu) (bnd _ hv)

theorem eval_same (cs : List Value) {x y : Value} (h : Same x y) : Same (eval x cs) (eval y cs) := by
  induction cs with
  | nil => exact rfl
  | cons c t ih => exact carryAdd (prod h ih) rfl

theorem secant_same (cs : List Value) {x y u v : Value} (h : Same x u) (k : Same y v) :
    Same (secant x y cs) (secant u v cs) := by
  induction cs with
  | nil => exact rfl
  | cons c t ih => exact carryAdd (eval_same t h) (prod k ih)

def packet (cs : List Value) : Packet where
  val := fun x => eval x cs
  sec := fun x y => secant x y cs
  respect := eval_same cs
  diagonal := fun h => secant_same cs h h
  change := fun x y => FiniteHornerSecant.exact_change x y cs
  modulus := modulus cs

theorem atlas (cs : List Value) {a b : Value} (ab : le a b) :
    FiniteTiltFTC.Atlas (P (packet cs)) (G (packet cs)) a b :=
  PolynomialPacket.atlas _ ab

theorem ordinary (cs : List Value) {a b : Value} (ab : le a b) :
    GaugeOrdinary.Conclusion (P (packet cs)) (G (packet cs)) a b :=
  PolynomialPacket.ordinary _ ab

#print axioms radius_pos
#print axioms bound
#print axioms joint
#print axioms modulus
#print axioms eval_same
#print axioms secant_same
#print axioms packet
#print axioms atlas
#print axioms ordinary
end HornerPacket
