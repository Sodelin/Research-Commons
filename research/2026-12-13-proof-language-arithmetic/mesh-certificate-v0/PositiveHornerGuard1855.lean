import GuardConverse1850
set_option autoImplicit false
namespace PositiveHornerGuard
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open FiniteHornerModulus (eval)
open MovingWindow (atom)
open EndpointMotion (add)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open FiniteMarginCover
variable {a b x : Value}

private theorem product_nonneg {u v : Int} (U : 0 ≤ u) (V : 0 ≤ v) : 0 ≤ u*v := by
  by_cases h : 0 < u
  · have q := scale h V
    rw [Int.mul_zero] at q
    exact q
  have e := anti U (order h)
  rw [←e,timesComm 0 v,Int.mul_zero]
  exact refl _

theorem eval_nonneg (hx : 0 ≤ x.v) (cs : List Value) (H : ∀ c ∈ cs, 0 ≤ c.v) :
    0 ≤ (eval x cs).v := by
  induction cs with
  | nil => exact refl _
  | cons c cs ih =>
    have u := ih (fun d h => H d (.tail c h))
    have v := H c (.head _)
    exact orderJoin (product_nonneg (product_nonneg hx u) (weak c.pos))
      (product_nonneg v (weak (mul x (eval x cs)).pos))

private theorem below_add (p c : Value) (hp : 0 ≤ p.v) : le c (add p c) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [←slide c.v p.d c.d,distributeLeft]
  have h : 0 ≤ p.v*c.d*c.d := product_nonneg (product_nonneg hp (weak c.pos)) (weak c.pos)
  have z := orderJoin h (refl (c.v*p.d*c.d))
  rw [comm 0 _,Int.add_zero] at z
  exact z

theorem local_margin (c : Value) (cs : List Value)
    (A : 0 ≤ a.v) (C : 0 < c.v) (H : ∀ d ∈ cs, 0 ≤ d.v) :
    Local (fun t => eval t (c::cs)) (a,b) := by
  left
  refine ⟨c,C,?_⟩
  intro t h
  have i := tri (product_nonneg A (weak t.pos)) h.1
  have j : 0 ≤ t.v := unscale a.pos (by rw [timesComm a.d t.v,Int.mul_zero]; exact i)
  exact below_add _ _ (product_nonneg j (eval_nonneg j cs H))

theorem auto_verify (c : Value) (cs : List Value) (ab : le a b)
    (A : 0 ≤ a.v) (C : 0 < c.v) (H : ∀ d ∈ cs, 0 ≤ d.v) :
    ∃ (n : Int) (s : RationalProgram.Tree),
      RationalProgram.verify a b s (.recip n (QuotientPacket.expression (c::cs))) = true := by
  obtain ⟨cells,cover,margin⟩ := (GuardConverse.collapse (c::cs) ab).mpr (local_margin c cs A C H)
  exact (QuotientPacket.guard_iff _ ab).mp (guard _ cells cover margin)

#print axioms eval_nonneg
#print axioms local_margin
#print axioms auto_verify
end PositiveHornerGuard
