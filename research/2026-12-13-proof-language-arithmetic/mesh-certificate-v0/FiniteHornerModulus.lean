import FiniteProductModulus
set_option autoImplicit false
namespace FiniteHornerModulus
open ModulusZone (Value)
open MovingWindow (Near atom)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open FiniteScalarModulus (major major_bounds)
open EndpointMotion (add)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open FamilyFTC (shiftSep)

def eval (x : Value) : List Value → Value
  | [] => atom 0
  | c::t => add (mul x (eval x t)) c

def enclosure (M : Int) : List Value → Int
  | [] => 1
  | c::t => M*enclosure M t+major c

def meter (M : Int) : List Value → Int → Int
  | [],_ => 1
  | _::t,j => (2*j)*enclosure M t + meter M t ((2*j)*M)

theorem enclosure_pos {M : Int} (hm : 0<M) (cs : List Value) :
    0<enclosure M cs := by
  induction cs with
  | nil => exact positive 0
  | cons c t ih =>
    change 0<M*enclosure M t+major c
    have h := weakStrict (weak (mulPos hm ih))
      (show (M*enclosure M t) < M*enclosure M t+major c from by
        have r := (gap _ _).mpr (show 0 < (M*enclosure M t+major c)-(M*enclosure M t) from by
          rw [Int.sub_eq_add_neg,comm (M*enclosure M t),asc,inverse,Int.add_zero]
          exact (major_bounds c).1)
        exact r)
    exact h

theorem encloses {M : Int} (hm : 0<M) {x : Value} (hx : Bounded M x) (cs : List Value) :
    Bounded (enclosure M cs) (eval x cs) := by
  induction cs with
  | nil => exact (major_bounds (atom 0)).2
  | cons c t ih =>
    exact bounded_add (bounded_mul (weak hm) (weak (enclosure_pos hm t)) hx ih) (major_bounds c).2

theorem continuity {M : Int} (hm : 0<M) (cs : List Value) {j : Int} (hj : 0<j) :
    0<meter M cs j ∧ ∀ x y, Bounded M x → Bounded M y →
      Near (meter M cs j) x y → Near j (eval x cs) (eval y cs) := by
  induction cs generalizing j with
  | nil =>
    exact ⟨positive 0,fun _ _ _ _ _ =>
      let h : ¬RelationalTail.Sep j (atom 0) (atom 0) := fun e =>
        noLt (refl _) (RelationalTail.pos hj e)
      ⟨h,h⟩⟩
  | cons c t ih =>
    let a := (2*j)*enclosure M t
    let b := meter M t ((2*j)*M)
    have q : 0<2*j := mulPos (positive 1) hj
    have p : 0<a := mulPos q (enclosure_pos hm t)
    obtain ⟨r,g⟩ := ih (mulPos q hm)
    change 0<a+b ∧ _
    have sr : 0<a+b := weakStrict (weak p) ((gap _ _).mpr (by
      rw [Int.sub_eq_add_neg,comm a,asc,inverse,Int.add_zero]
      exact r))
    refine ⟨sr,?_⟩
    intro x y hx hy e
    have h := FiniteProductModulus.product (fun z=>z) (fun z=>eval z t) (Bounded M) hj p r
      (fun _ _ _ _ h=>h) g (fun _ h=>h) (fun _ h=>encloses hm h t) hx hy e
    exact ⟨fun s=>h.1 ((shiftSep _ _ _ _).mp s),fun s=>h.2 ((shiftSep _ _ _ _).mp s)⟩

#print axioms enclosure_pos
#print axioms encloses
#print axioms continuity
end FiniteHornerModulus
