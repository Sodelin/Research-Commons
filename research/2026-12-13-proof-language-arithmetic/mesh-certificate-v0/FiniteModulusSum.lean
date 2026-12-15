import CircleCredit
import FiniteScalarRank
set_option autoImplicit false
namespace FiniteModulusSum
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open MovingWindow (Near)
open EndpointMotion (add)

theorem monotone {k j : Int} {x y : Value} (p : 0<k) (h : k≤j)
    (close : Near j x y) : Near k x y := by
  have rise {u v : Value} (s : RelationalTail.Sep k u v) : RelationalTail.Sep j u v :=
    tri s (rightScale ((gap _ _).mp (RelationalTail.pos p s)) h)
  exact ⟨fun e=>close.1 (rise e),fun e=>close.2 (rise e)⟩

theorem int_sum (a b : Int) (h : 0<a) (k : 0<b) : a≤a+b ∧ b≤a+b := by
  have l := orderJoin (refl a) (weak k)
  have r := orderJoin (weak h) (refl b)
  rw [Int.add_zero] at l
  rw [comm 0 b,Int.add_zero] at r
  exact ⟨l,r⟩

/-- An explicit common source precision for adding two scalar readings.
    Both input comparisons may hold only on a chosen domain. -/
theorem sum (F G : Value → Value) (I : Value → Prop) {j a b : Int}
    (ha : 0<a) (hb : 0<b)
    (f : ∀ x y, I x → I y → Near a x y → Near (2*j) (F x) (F y))
    (g : ∀ x y, I x → I y → Near b x y → Near (2*j) (G x) (G y))
    {x y : Value} (ix : I x) (iy : I y) (e : Near (a+b) x y) :
      Near j (add (F x) (G x)) (add (F y) (G y)) := by
  have pq := int_sum a b ha hb
  have l := f x y ix iy (monotone ha pq.1 e)
  have r := g x y ix iy (monotone hb pq.2 e)
  exact ⟨CircleCompletion.joinNear l.1 r.1,CircleCompletion.joinNear l.2 r.2⟩

#print axioms monotone
#print axioms int_sum
#print axioms sum
end FiniteModulusSum
