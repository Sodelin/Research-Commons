import UniformCellPlan
set_option autoImplicit false
namespace CoherentZones
open ModulusZone

def CloseAt (p : Int) (a b : Value) : Prop :=
  let Δ := p*(a.v*b.d-b.v*a.d);
  -(a.d*b.d)<Δ ∧ Δ<a.d*b.d

-- A joint modulus concerns two independent tails, not an exact real
-- point or two calls that must return the same representative.
def Joint (a b : Nat → Value) : Prop :=
  ∀ p : Int, 0<p → ∃ i j : Nat,
    ∀ r s, i≤r → j≤s → CloseAt p (a r) (b s)

def OftenIn (z : Sample) (x : Nat → Value) : Prop :=
  ∀ i, ∃ r, i≤r ∧ InBand z (x r)

theorem cross_of_often {z w : Sample} {a b : Nat → Value}
    (close : Joint a b) (hz : OftenIn z a) (hw : OftenIn w b) : Cross z w := by
  obtain ⟨i,j,h⟩ := close (z.Q*w.Q) (Int.mul_pos z.pos w.pos)
  obtain ⟨r,ir,zr⟩ := hz i
  obtain ⟨s,js,ws⟩ := hw j
  exact name_cross zr ws (h r s ir js)

-- Widen a rational band by one over K to tolerate approximation at a
-- true endpoint. Preserve positive denominator and keep exact centers.
def expanded (z : Sample) (K : Int) (hK : 0<K) : Sample :=
  ⟨(z.L-z.E)*K-z.Q,(z.U+z.E)*K+z.Q,z.Q*K,0,
    Int.mul_pos z.pos hK,by decide⟩

-- At a fixed pair of stocks an integer gap is either absent or costs
-- at least one unit. The total widening is 2/K.
theorem recover {z w : Sample} {K : Int} (hK : 0<K) (large : 2*(z.Q*w.Q)<K)
    (h : Cross (expanded z K hK) (expanded w K hK)) : Cross z w := by
  have side (L U q r : Int) (bound : 2*(q*r)<K)
      (h : (L*K-q)*(r*K)≤(U*K+r)*(q*K)) : L*r≤U*q := by
    apply Int.le_of_not_gt
    intro before
    have gap : 1≤L*r-U*q := by omega
    have low := Int.mul_le_mul_of_nonneg_right gap (Int.le_of_lt hK)
    have identity : (L*K-q)*(r*K)-(U*K+r)*(q*K) =
        ((L*r-U*q)*K - (q*r+q*r))*K := by
      simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
        Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega
    have hp : ((L*r-U*q)*K - (q*r+q*r))*K≤0*K := by
      rw [←identity,Int.zero_mul]
      omega
    have claim := Int.le_of_mul_le_mul_right hp hK
    rw [Int.one_mul] at low
    omega
  constructor
  · apply side _ _ _ _ large
    simpa [Cross,expanded] using h.1
  · apply side _ _ _ _ (by rwa [Int.mul_comm w.Q z.Q])
    simpa [Cross,expanded] using h.2

-- No approximation ever has to lie inside the unexpanded band.
theorem cross_of_approaching {z w : Sample} {a b : Nat → Value}
    (same : Joint a b)
    (hz : ∀ K (p : 0<K), OftenIn (expanded z K p) a)
    (hw : ∀ K (p : 0<K), OftenIn (expanded w K p) b) : Cross z w := by
  let K := 2*(z.Q*w.Q)+1
  have k : 0<K := by
    have t := Int.mul_pos z.pos w.pos
    unfold K
    omega
  exact recover k (by unfold K; omega)
    (cross_of_often same (hz K k) (hw K k))
#print axioms cross_of_often
#print axioms recover
#print axioms cross_of_approaching
end CoherentZones
