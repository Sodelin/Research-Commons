import SecantPatchModulus
set_option autoImplicit false
namespace SecantApartGuard
open ModulusZone (Value)
open MovingWindow (Near)
open AdjacentSplice (delta Same)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalProgram (Away)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
variable {x y u v : Value} {k : Int}

def displacement (x y : Value) := add y (neg x)

theorem positive (h : Sep k x y) : Away k (displacement x y) := by
  left
  change y.d*x.d ≤ k*(y.v*x.d+(-x.v)*y.d)
  rw [RationalProgram.nt,←Int.sub_eq_add_neg,timesComm y.d x.d]
  exact h

theorem negative (h : Sep k y x) : Away k (displacement x y) := by
  right
  change y.d*x.d ≤ k*(-(y.v*x.d+(-x.v)*y.d))
  rw [RationalProgram.nt,←Int.sub_eq_add_neg,diff (x.v*y.d)]
  exact h

private theorem separated (hk : 0<k) (h : Sep k x y)
    (l : Near (2*(2*k)) x u) (r : Near (2*(2*k)) y v) :
    Sep (2*(2*k)) u v := by
  have pp := mulPos (show (0:Int)<2 from SignedOrderCore.positive 1) hk
  have t := FiniteModulusSum.int_sum (2*k) (2*k) pp pp
  have e : (2:Int)*(2*k)=(2*k)+(2*k) := by
    calc
      _ = (1+1)*(2*k) := rfl
      _ = _ := (distributeLeft 1 1 (2*k)).trans (by rw [Int.one_mul])
  have m : 2*k≤2*(2*k) := e.symm ▸ t.1
  have f := (RelationalTail.split h u).resolve_left (FiniteModulusSum.monotone pp m l).1
  exact (RelationalTail.split f v).resolve_right r.2

private theorem reflex_near {j : Int} (hj : 0<j) : Near j x x :=
  CanonicalSecant.same_near hj (show Same x x from rfl)

theorem stable (hk : 0<k) (h : ¬Near k x y)
    (l : Near (2*(2*k)) x u) (r : Near (2*(2*k)) y v) :
    Away k (displacement x y) ∧ Away (2*(2*k)) (displacement u v) ∧
    (¬Same x y) ∧ (¬Same u v) := by
  have pp := mulPos (show (0:Int)<2 from SignedOrderCore.positive 1) (mulPos (show (0:Int)<2 from SignedOrderCore.positive 1) hk)
  change 0<2*(2*k) at pp
  by_cases p : x.d*y.d≤k*(y.v*x.d-x.v*y.d)
  · have P : Sep k x y := p
    have q := separated hk P l r
    exact ⟨positive P,positive q,fun e => (CanonicalSecant.same_near hk e).1 P,
      fun e => (CanonicalSecant.same_near pp e).1 q⟩
  have P : Sep k y x := order (fun f => h ⟨p,fun e => noLt e f⟩)
  have q := separated hk P r l
  exact ⟨negative P,negative q,fun e => (CanonicalSecant.same_near hk e).2 P,
    fun e => (CanonicalSecant.same_near pp e).2 q⟩

#print axioms positive
#print axioms negative
#print axioms stable
end SecantApartGuard
