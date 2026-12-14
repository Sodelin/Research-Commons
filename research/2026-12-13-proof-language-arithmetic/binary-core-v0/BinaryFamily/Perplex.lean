import BinaryFamily.SymmetryPlane

namespace Perplex

/-- j is a port exchange. The definition uses no signed operation. -/
def passJ {A : Type} (v : A × A) : A × A := (v.2,v.1)

theorem passJ_twice {A : Type} (v : A × A) : passJ (passJ v)=v :=
  match v with
  | (a,b) => Eq.refl (a,b)

theorem passJ_on_unsigned_plane (z : UnsignedPlane.Plane Nat) :
    (UnsignedPlane.read (passJ z).1,UnsignedPlane.read (passJ z).2) =
       passJ (UnsignedPlane.read z.1,UnsignedPlane.read z.2) := rfl

/-- Separate adapter with exact integer coefficients; real-variable
    differential calculus is not part of this module. -/
def product (x y : Int × Int) : Int × Int :=
  (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1)

def unitJ : Int × Int := (0,1)

theorem multiplication_by_j (x : Int × Int) : product unitJ x=passJ x := by
  apply Prod.ext <;> simp [product,unitJ,passJ]

theorem j_squared : product unitJ unitJ = (1,0) := rfl

theorem nonzero_zero_divisors :
    ((1,1) : Int × Int) ≠ (0,0) ∧ ((1,-1) : Int × Int) ≠ (0,0) ∧
    product (1,1) (1,-1)=(0,0) := by decide

def light (z : Int × Int) : Int × Int := (z.1+z.2,z.1-z.2)

theorem light_injective (x y : Int × Int) (h : light x = light y) : x=y := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext <;> simp only [light] at * <;> omega

theorem light_multiplies_separately (x y : Int × Int) :
    light (product x y) =
      ((light x).1*(light y).1,(light x).2*(light y).2) := by
  apply Prod.ext <;>
    simp only [light, product, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul] <;>
    omega

theorem light_j (x : Int × Int) :
    light (passJ x) = ((light x).1,-(light x).2) := by
  apply Prod.ext <;> simp only [light,passJ] <;> omega

def norm (x : Int × Int) : Int := (light x).1*(light x).2

theorem norm_difference (x : Int × Int) :
    norm x = x.1*x.1-x.2*x.2 := by
  simp only [norm,light,Int.add_mul,Int.mul_sub,Int.mul_comm x.1 x.2]
  omega

theorem norm_product (x y : Int × Int) : norm (product x y) = norm x*norm y := by
  unfold norm
  rw [light_multiplies_separately]
  change ((light x).1*(light y).1)*((light x).2*(light y).2) =
    ((light x).1*(light x).2)*((light y).1*(light y).2)
  ac_rfl

#print axioms passJ_twice
#print axioms passJ_on_unsigned_plane
#print axioms j_squared
#print axioms nonzero_zero_divisors
#print axioms light_multiplies_separately
#print axioms light_injective
#print axioms norm_product
end Perplex
