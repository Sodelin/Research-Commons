import OrdinateStock
import ModulusZone
set_option autoImplicit false
namespace RoundedModulus
open ModulusZone PairArithmetic

def sample (a : Value) (Q E : Int) (hQ : 0<Q) (hE : 0≤E) : Sample :=
  let k := OrdinateStock.tick a.v a.d Q
  ⟨k,k+1,Q,E,hQ,hE⟩

theorem base (a : Value) (Q E : Int) (hQ : 0<Q) (hE : 0≤E) :
    Base (sample a Q E hQ hE) a := by
  obtain ⟨l,u⟩ := OrdinateStock.packet a.v a.d Q a.pos
  change OrdinateStock.tick a.v a.d Q*a.d≤Q*a.v ∧
    Q*a.v≤(OrdinateStock.tick a.v a.d Q+1)*a.d
  rw [timesComm _ a.d,timesComm Q a.v,timesComm _ a.d]
  have w : a.v*Q ≤ a.v*Q+1 := by
    change Int.NonNeg (a.v*Q+1-a.v*Q)
    rw [comm (a.v*Q),Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk 1
  exact ⟨l,OrdinateStock.tri w u⟩

theorem all_points {Point : Type} (value : Point → Value) (inside : Point → Prop)
    (anchor : Point) (Q E : Int) (hQ : 0<Q) (hE : 0≤E)
    (osc : ∀ x, inside x → Near (sample (value anchor) Q E hQ hE) (value anchor) (value x)) :
    ∀ x, inside x → InBand (sample (value anchor) Q E hQ hE) (value x) :=
  fun x hx => inflate (base (value anchor) Q E hQ hE) (osc x hx)

theorem width (a : Value) (Q E : Int) (hQ : 0<Q) (hE : 0≤E) :
    let s := sample a Q E hQ hE;
    (s.U+E)-(s.L-E)=1+2*E := by
  let k := OrdinateStock.tick a.v a.d Q
  change (k+1+E)-(k-E)=1+2*E
  have t : 2*E = E+E := by
    change (1+1:Int)*E=_
    rw [distributeLeft,Int.one_mul]
  rw [t,Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.neg_neg,
      asc k 1 E,shuffle k (1+E) (-k) E,inverse,comm 0,Int.add_zero,asc]

#print axioms base
#print axioms all_points
#print axioms width
end RoundedModulus
