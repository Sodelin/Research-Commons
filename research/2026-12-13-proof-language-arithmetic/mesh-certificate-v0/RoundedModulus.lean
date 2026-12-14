import OrdinateStock
import ModulusZone
set_option autoImplicit false
namespace RoundedModulus
open ModulusZone

def sample (a : Value) (Q E : Int) (hQ : 0<Q) (hE : 0≤E) : Sample :=
  let k := OrdinateStock.tick a.v a.d Q
  ⟨k,k+1,Q,E,hQ,hE⟩

theorem base (a : Value) (Q E : Int) (hQ : 0<Q) (hE : 0≤E) :
    Base (sample a Q E hQ hE) a := by
  obtain ⟨l,u⟩ := OrdinateStock.packet a.v a.d Q a.pos
  change OrdinateStock.tick a.v a.d Q*a.d≤Q*a.v ∧
    Q*a.v≤(OrdinateStock.tick a.v a.d Q+1)*a.d
  exact ⟨by simpa only [Int.mul_comm] using l,
    by simpa only [Int.mul_comm] using Int.le_of_lt u⟩

theorem all_points {Point : Type} (value : Point → Value) (inside : Point → Prop)
    (anchor : Point) (Q E : Int) (hQ : 0<Q) (hE : 0≤E)
    (osc : ∀ x, inside x → Near (sample (value anchor) Q E hQ hE) (value anchor) (value x)) :
    ∀ x, inside x → InBand (sample (value anchor) Q E hQ hE) (value x) :=
  fun x hx => inflate (base (value anchor) Q E hQ hE) (osc x hx)

theorem width (a : Value) (Q E : Int) (hQ : 0<Q) (hE : 0≤E) :
    let s := sample a Q E hQ hE;
    (s.U+E)-(s.L-E)=1+2*E := by
  simp only [sample]
  omega

#print axioms base
#print axioms all_points
#print axioms width
end RoundedModulus
