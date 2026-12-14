import Init
import Init.Omega
set_option autoImplicit false
namespace OrdinateStock

-- A quotient-free checking condition; the constructor below uses
-- Euclidean division on an integer stock. Negative N is permitted.
def FloorBand (N D Q k : Int) : Prop :=
  D*k≤N*Q ∧ N*Q<D*(k+1)

def tick (N D Q : Int) : Int := (N*Q)/D

theorem packet (N D Q : Int) (hD : 0<D) : FloorBand N D Q (tick N D Q) := by
  have e := Int.emod_add_ediv (N*Q) D
  have a := Int.emod_nonneg (N*Q) (show D≠0 by omega)
  have b := Int.emod_lt_of_pos (N*Q) hD
  unfold FloorBand tick
  rw [Int.mul_add,Int.mul_one]
  exact ⟨by omega,by omega⟩

-- Directed half-open bands compare without fixing representatives.
theorem directed {N D M E Q k j : Int}
    (hD : 0<D) (hE : 0<E) (hQ : 0<Q) (value : N*E≤M*D)
    (a : FloorBand N D Q k) (b : FloorBand M E Q j) : k≤j := by
  have x := Int.mul_le_mul_of_nonneg_right a.1 (Int.le_of_lt hE)
  have y := Int.mul_le_mul_of_nonneg_right value (Int.le_of_lt hQ)
  have z := Int.mul_lt_mul_of_pos_right b.2 hD
  have w : D*E*k < D*E*(j+1) := by
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at x y z ⊢
    omega
  have t := Int.lt_of_mul_lt_mul_left w (Int.le_of_lt (Int.mul_pos hD hE))
  omega

theorem same {N D M E Q k j : Int}
    (hD : 0<D) (hE : 0<E) (hQ : 0<Q) (value : N*E=M*D)
    (a : FloorBand N D Q k) (b : FloorBand M E Q j) : k=j :=
  Int.le_antisymm (directed hD hE hQ (by omega) a b)
    (directed hE hD hQ (by omega) b a)

theorem ticks_independent {N D M E Q : Int}
    (hD : 0<D) (hE : 0<E) (hQ : 0<Q) (value : N*E=M*D) :
    tick N D Q=tick M E Q :=
  same hD hE hQ value (packet N D Q hD) (packet M E Q hE)

theorem negative_regression : tick (-1) 2 1 = -1 := rfl

#print axioms packet
#print axioms directed
#print axioms ticks_independent
#print axioms negative_regression
end OrdinateStock
