import Init
import Init.Omega
set_option autoImplicit false
namespace SplitBudget

structure Pair where
  value : Int
  first : Bool
  second : Bool

def Pair.effect (p : Pair) : Int :=
  (if p.first then p.value else 0) - (if p.second then p.value else 0)

def Pair.swapped (p : Pair) : Pair := ⟨-p.value, p.second, p.first⟩

theorem swap_invariant (p : Pair) : p.swapped.effect = p.effect := by
  rcases p with ⟨v,a,b⟩
  cases a <;> cases b <;> simp [Pair.swapped,Pair.effect]

def Pair.cost (p : Pair) (weight : Int) : Int :=
  if p.first = p.second then 0 else weight

theorem local_band (p : Pair) (w rate : Int)
    (bound : - (rate*w) ≤ p.value ∧ p.value ≤ rate*w) :
    -(rate*p.cost w) ≤ p.effect ∧ p.effect ≤ rate*p.cost w := by
  rcases p with ⟨v,a,b⟩
  change -(rate*w) ≤ v ∧ v ≤ rate*w at bound
  cases a <;> cases b
  · change -(rate*0) ≤ 0 ∧ 0 ≤ rate*0
    rw [Int.mul_zero, Int.neg_zero]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  · change -(rate*w) ≤ 0-v ∧ 0-v ≤ rate*w
    rw [Int.zero_sub]
    exact ⟨Int.neg_le_neg bound.2,
      by simpa only [Int.neg_neg] using Int.neg_le_neg bound.1⟩
  · change -(rate*w) ≤ v-0 ∧ v-0 ≤ rate*w
    rw [Int.sub_zero]
    exact bound
  · change -(rate*0) ≤ v-v ∧ v-v ≤ rate*0
    rw [Int.sub_self, Int.mul_zero, Int.neg_zero]
    exact ⟨Int.le_refl _, Int.le_refl _⟩

def tally {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a::as => f a + tally f as

theorem tally_band {α : Type} (f b : α → Int) (xs : List α)
    (h : ∀ x, x ∈ xs → -b x ≤ f x ∧ f x ≤ b x) :
    -(tally b xs) ≤ tally f xs ∧ tally f xs ≤ tally b xs := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    obtain ⟨a,c⟩ := h x (List.mem_cons_self ..)
    obtain ⟨d,e⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [tally]
    constructor <;> omega

theorem tally_scale {α : Type} (f : α → Int) (r : Int) (xs : List α) :
    tally (fun a => r * f a) xs = r * tally f xs := by
  induction xs with
  | nil => simp [tally]
  | cons a as ih => simp [tally,ih,Int.mul_add]

theorem tally_swap (xs : List Pair) :
    tally Pair.effect (xs.map Pair.swapped) = tally Pair.effect xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tally,ih,swap_invariant]

theorem split_band (xs : List (Pair × Int)) (r : Int)
    (h : ∀ x, x ∈ xs → -(r*x.2) ≤ x.1.value ∧ x.1.value ≤ r*x.2) :
    -(r * tally (fun x => x.1.cost x.2) xs) ≤ tally (fun x => x.1.effect) xs ∧
    tally (fun x => x.1.effect) xs ≤ r * tally (fun x => x.1.cost x.2) xs := by
  have b := tally_band (fun x : Pair × Int => x.1.effect)
    (fun x => r*x.1.cost x.2) xs (fun x hx => local_band x.1 x.2 r (h x hx))
  rw [tally_scale] at b
  exact b

-- Two supplied representations can be compared directly through any
-- common readout; their eligible split costs need not have the same roster.
theorem compare (xs ys : List (Pair × Int)) (r s x y z : Int)
    (hx : ∀ a, a ∈ xs → -(r*a.2) ≤ a.1.value ∧ a.1.value ≤ r*a.2)
    (hy : ∀ a, a ∈ ys → -(s*a.2) ≤ a.1.value ∧ a.1.value ≤ s*a.2)
    (rx : x-z = tally (fun a => a.1.effect) xs)
    (ry : y-z = tally (fun a => a.1.effect) ys) :
    let budget := r*tally (fun a => a.1.cost a.2) xs + s*tally (fun a => a.1.cost a.2) ys;
    -budget ≤ x-y ∧ x-y ≤ budget := by
  obtain ⟨a,b⟩ := split_band xs r hx
  obtain ⟨c,d⟩ := split_band ys s hy
  dsimp only
  constructor <;> omega

#print axioms local_band
#print axioms tally_band
#print axioms tally_scale
#print axioms swap_invariant
#print axioms tally_swap
#print axioms split_band
#print axioms compare
end SplitBudget
