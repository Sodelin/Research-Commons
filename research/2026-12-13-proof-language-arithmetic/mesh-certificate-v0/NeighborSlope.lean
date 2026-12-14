import Init
import Init.Omega
set_option autoImplicit false

namespace NeighborSlope

def Band (scale lo hi : Int) (x y : Nat → Int) (a b : Nat) : Prop :=
  lo*(x b-x a) ≤ scale*(y b-y a) ∧
    scale*(y b-y a) ≤ hi*(x b-x a)

theorem join {s l h : Int} {x y : Nat → Int} {a b c : Nat}
    (p : Band s l h x y a b) (q : Band s l h x y b c) :
    Band s l h x y a c := by
  simp only [Band,Int.mul_sub] at p q ⊢
  omega

theorem adjacent_to_endpoints {s l h : Int} {x y : Nat → Int} (a n : Nat)
    (edge : ∀ i, a≤i → i<a+n → Band s l h x y i (i+1)) :
    Band s l h x y a (a+n) := by
  induction n with
  | zero => simp [Band]
  | succ n ih =>
    have first := ih (fun i hi hj => edge i hi (by omega))
    exact join first (edge (a+n) (by omega) (by omega))

-- Only a refinement containing the requested endpoints is needed.
-- Integer coordinate/readout scales stay separate.
theorem transport_from_refinement
    {s l h X Y : Int} {fineX fineY : Nat → Int}
    {u v A B : Int} {a n : Nat}
    (px : 0<X) (py : 0<Y)
    (x₀ : fineX a=X*u) (x₁ : fineX (a+n)=X*v)
    (y₀ : fineY a=Y*A) (y₁ : fineY (a+n)=Y*B)
    (edge : ∀ i, a≤i → i<a+n →
      Band (X*s) (Y*l) (Y*h) fineX fineY i (i+1)) :
    l*(v-u)≤s*(B-A) ∧ s*(B-A)≤h*(v-u) := by
  have p := adjacent_to_endpoints a n edge
  unfold Band at p
  rw [x₀,x₁,y₀,y₁,←Int.mul_sub,←Int.mul_sub] at p
  have L : Y*l*(X*(v-u))=(X*Y)*(l*(v-u)) := by ac_rfl
  have M : X*s*(Y*(B-A))=(X*Y)*(s*(B-A)) := by ac_rfl
  have H : Y*h*(X*(v-u))=(X*Y)*(h*(v-u)) := by ac_rfl
  rw [L,M,H] at p
  exact ⟨Int.le_of_mul_le_mul_left p.1 (Int.mul_pos px py),
         Int.le_of_mul_le_mul_left p.2 (Int.mul_pos px py)⟩

structure FineWindow (s l h u v A B : Int) where
  X : Int
  Y : Int
  posX : 0<X
  posY : 0<Y
  x : Nat → Int
  y : Nat → Int
  first : Nat
  length : Nat
  x₀ : x first=X*u
  x₁ : x (first+length)=X*v
  y₀ : y first=Y*A
  y₁ : y (first+length)=Y*B
  edges : ∀ i, first≤i → i<first+length →
    Band (X*s) (Y*l) (Y*h) x y i (i+1)

theorem verified_window {s l h u v A B : Int} (w : FineWindow s l h u v A B) :
    l*(v-u)≤s*(B-A) ∧ s*(B-A)≤h*(v-u) :=
  transport_from_refinement w.posX w.posY w.x₀ w.x₁ w.y₀ w.y₁ w.edges

-- The checked grid need not be fixed across different endpoints or tolerances.
theorem windows_on_demand (s l h : Nat → Int) (inside : Int → Prop)
    (read : Int → Int)
    (produce : ∀ k u v, inside u → inside v → u<v →
      Nonempty (FineWindow (s k) (l k) (h k) u v (read u) (read v))) :
    ∀ k u v, inside u → inside v → u<v →
       l k*(v-u)≤s k*(read v-read u) ∧ s k*(read v-read u)≤h k*(v-u) := by
  intro k u v hu hv huv
  obtain ⟨w⟩ := produce k u v hu hv huv
  exact verified_window w

#print axioms windows_on_demand
#print axioms adjacent_to_endpoints
#print axioms transport_from_refinement
end NeighborSlope
