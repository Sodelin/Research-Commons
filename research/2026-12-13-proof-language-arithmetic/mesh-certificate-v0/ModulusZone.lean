import Init
import Init.Omega
set_option autoImplicit false
namespace ModulusZone

structure Value where
  v : Int
  d : Int
  pos : 0<d
structure Sample where
  L : Int
  U : Int
  Q : Int
  E : Int
  pos : 0<Q
  err : 0≤E

def Base (z : Sample) (s : Value) :=
  z.L*s.d≤z.Q*s.v ∧ z.Q*s.v≤z.U*s.d

def Near (z : Sample) (s y : Value) :=
  let Δ := z.Q*(y.v*s.d-s.v*y.d)
  let G := z.E*(s.d*y.d);
  -G≤Δ ∧ Δ≤G

def InBand (z : Sample) (y : Value) :=
  (z.L-z.E)*y.d≤z.Q*y.v ∧ z.Q*y.v≤(z.U+z.E)*y.d

theorem inflate {z : Sample} {s y : Value} (h : Base z s) (m : Near z s y) :
    InBand z y := by
  have l := Int.mul_le_mul_of_nonneg_right h.1 (Int.le_of_lt y.pos)
  have u := Int.mul_le_mul_of_nonneg_right h.2 (Int.le_of_lt y.pos)
  unfold InBand
  constructor <;> apply Int.le_of_mul_le_mul_left _ s.pos <;>
    simp only [Near,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,
      Int.mul_left_comm,Int.mul_comm] at m l u ⊢ <;> omega

def Cross (z w : Sample) :=
  (z.L-z.E)*w.Q ≤ (w.U+w.E)*z.Q ∧ (w.L-w.E)*z.Q ≤ (z.U+z.E)*w.Q

theorem overlap {z w : Sample} {y : Value} (h : InBand z y) (g : InBand w y) :
    Cross z w := by
  have l := Int.mul_le_mul_of_nonneg_left h.1 (Int.le_of_lt w.pos)
  have u := Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt w.pos)
  have i := Int.mul_le_mul_of_nonneg_left g.1 (Int.le_of_lt z.pos)
  have j := Int.mul_le_mul_of_nonneg_left g.2 (Int.le_of_lt z.pos)
  unfold Cross
  constructor <;> apply Int.le_of_mul_le_mul_left _ y.pos <;>
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at l u i j ⊢ <;> omega

-- Every point in a certified zone, including unsampled points. Indices
-- may bundle unrelated meshes, stock levels, and arbitrary local radii.
theorem all_points {X I : Type} (f : X → Value) (s : I → X)
    (zone : I → X → Prop) (z : I → Sample)
    (base : ∀ i, Base (z i) (f (s i)))
    (modulus : ∀ i x, zone i x → Near (z i) (f (s i)) (f x)) :
    (∀ i x, zone i x → InBand (z i) (f x)) ∧
    (∀ i j x, zone i x → zone j x → Cross (z i) (z j)) := by
  have h (i : I) (x : X) (p : zone i x) := inflate (base i) (modulus i x p)
  exact ⟨h,fun i j x a b => overlap (h i x a) (h j x b)⟩

-- A sufficiently narrow certificate controls every pair simultaneously.
theorem local_diameter {z : Sample} {x y : Value} (h : InBand z x) (g : InBand z y)
    {k : Int} (hk : 0<k) (fine : k*((z.U+z.E)-(z.L-z.E))<z.Q) :
    k*(x.v*y.d-y.v*x.d)<x.d*y.d := by
  have u := Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt (Int.mul_pos hk y.pos))
  have l := Int.mul_le_mul_of_nonneg_left g.1 (Int.le_of_lt (Int.mul_pos hk x.pos))
  have d := Int.mul_lt_mul_of_pos_right fine (Int.mul_pos x.pos y.pos)
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt z.pos)
  simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at u l d ⊢
  omega

-- Openness is used only to pass the selected narrow zone to a neighborhood.
-- The witness depends on the requested precision and point, never on y.
theorem neighborhoods {X I : Type} (f : X → Value) (zone : I → X → Prop)
    (nbhd : X → (X → Prop) → Prop) (z : I → Sample)
    (valid : ∀ i x, zone i x → InBand (z i) (f x))
    (narrow : ∀ x k, 0<k → ∃ i, zone i x ∧ nbhd x (zone i) ∧
      k*(((z i).U+(z i).E)-((z i).L-(z i).E))<(z i).Q) :
    ∀ x k, 0<k → ∃ i, zone i x ∧ nbhd x (zone i) ∧
      ∀ y, zone i y →
        let t := k*((f x).v*(f y).d-(f y).v*(f x).d)
        let D := (f x).d*(f y).d;
        -D<t ∧ t<D := by
  intro x k hk
  obtain ⟨i,h,n,r⟩ := narrow x k hk
  refine ⟨i,h,n,?_⟩
  intro y hy
  have a := local_diameter (valid i x h) (valid i y hy) hk r
  have b := local_diameter (valid i y hy) (valid i x h) hk r
  dsimp only
  rw [Int.mul_comm (f y).d (f x).d] at b
  rw [Int.mul_sub] at a b ⊢
  constructor <;> omega

#print axioms neighborhoods
#print axioms all_points
#print axioms local_diameter
end ModulusZone
