import SpikeSlotChoice
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed

variable (a d : Nat) (g : Nat → Nat)

def Halt (n : Nat) := ∀ i, n ≤ i → g i = 0
def LitFrom (s : Nat → Bool) (b : Nat) := ∀ j, b ≤ j → s j = true

theorem plateau (n : Nat) (h : Halt g n) (i : Nat) (l : n ≤ i) :
    revised a d g i = revised a d g n := by
  induction l with
  | refl => rfl
  | @step j e ih =>
    rw [revised,if_pos (h j e)]
    exact ih

def haltDec (n : Nat) (h : Halt g n) (j : Nat) : Decidable (forbidden a d g (fun _ => True) j) :=
  match finiteDec a d g n j with
  | .isTrue p => .isTrue (by obtain ⟨i,_,q⟩ := p; exact ⟨i,True.intro,q⟩)
  | .isFalse p => .isFalse (by
      rintro ⟨i,_,l,b⟩
      cases Nat.lt_or_ge n i with
      | inr e => exact p ⟨i,e,l,b⟩
      | inl e =>
        cases i with
        | zero => exact Nat.not_lt_zero _ e
        | succ i =>
          have z := h i (Nat.le_of_lt_succ e)
          rw [lo,z] at l
          rw [revised,if_pos z] at b
          exact Nat.not_lt_of_ge l b)

theorem all_lit (n : Nat) (h : Halt g n) :
    LitFrom (stream a d g _ (haltDec a d g n h)) (revised a d g n) := by
  intro j e
  apply (bright a d g _ (haltDec a d g n h) j).mpr
  rintro ⟨i,_,_,b⟩
  cases Nat.le_total n i with
  | inl l =>
    rw [plateau a d g n h i l] at b
    exact Nat.not_lt_of_ge e b
  | inr l => exact Nat.not_lt_of_ge (Nat.le_trans (ascending a d g l) e) b

def haltBuild (n : Nat) (h : Halt g n) :
    {s : Nat → Bool // realizes a d g s ∧ LitFrom s (revised a d g n)} :=
  ⟨_, ⟨promise a d g _ (haltDec a d g n h),fun i =>
    sharp a d g _ (haltDec a d g n h) i (fun _ _ => True.intro)⟩, all_lit a d g n h⟩

theorem maximal (n : Nat) (h : Halt g n) {s : Nat → Bool} (r : realizes a d g s)
    (j : Nat) (e : s j = true) : (haltBuild a d g n h).val j = true := by
  apply (bright a d g _ (haltDec a d g n h) j).mpr
  rintro ⟨i,_,b⟩
  exact Bool.false_ne_true (((necessary a d g r j).2 i b).symm.trans e)

theorem tail_lower (hd : 0 < d) {s : Nat → Bool} (r : realizes a d g s) {b : Nat}
    (t : LitFrom s b) (i : Nat) : revised a d g i ≤ b := by
  have paid : ∀ k, revised a d g k = lo a d g k + d → revised a d g k ≤ b := by
    intro k e
    apply Nat.le_of_not_gt
    intro h
    have mismatch : ∀ j, b ≤ j → blocked a d g j k → False :=
      fun j m u => Bool.false_ne_true (((necessary a d g r j).2 k u).symm.trans (t j m))
    cases Nat.le_total b (lo a d g k) with
    | inl l =>
      apply mismatch _ l
      exact ⟨Nat.le_refl _,by rw [e]; exact Nat.lt_add_of_pos_right hd⟩
    | inr l => exact mismatch b (Nat.le_refl b) ⟨l,h⟩
  induction i with
  | zero => exact paid 0 rfl
  | succ i ih =>
    cases Nat.decEq (g i) 0 with
    | isTrue z =>
      rw [revised,if_pos z]
      exact ih
    | isFalse z =>
      apply paid
      rw [revised,if_neg z,lo]

theorem halt_iff (hd : 0 < d) (n : Nat) :
    Halt g n ↔ ∃ s, realizes a d g s ∧ LitFrom s (revised a d g n) := by
  constructor
  · intro h
    exact ⟨_,(haltBuild a d g n h).property⟩
  · rintro ⟨s,r,t⟩ i l
    have u := tail_lower a d g hd r t (i+1)
    have v := (below a d g (i+1)).1
    rw [lo] at v
    cases Nat.decEq (g i) 0 with
    | isTrue z => exact z
    | isFalse z =>
      exact False.elim (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero z))
        (Nat.le_trans v (Nat.le_trans u (ascending a d g l))))

theorem tail_exact (hd : 0 < d) (n : Nat) (h : Halt g n) (b : Nat) :
    (∃ s, realizes a d g s ∧ LitFrom s b) ↔ revised a d g n ≤ b :=
  ⟨fun ⟨_,r,t⟩ => tail_lower a d g hd r t n,
   fun l => ⟨_,(haltBuild a d g n h).property.1,
     fun j m => (haltBuild a d g n h).property.2 j (Nat.le_trans l m)⟩⟩

theorem never_lit (hd : 0 < d) (c : CofinalColor (progress g) true)
    {s : Nat → Bool} (r : realizes a d g s) (b : Nat) : ¬LitFrom s b :=
  fun t => Nat.lt_irrefl b (Nat.le_trans (enough a d g c (b+1)) (tail_lower a d g hd r t _))

theorem instant {s : Nat → Bool} (r : realizes a 0 g s) : LitFrom s 0 := by
  intro j _
  obtain ⟨w,_⟩ := r
  obtain ⟨k,f,h,e⟩ := w j
  exact (congrArg s (Nat.le_antisymm f h)).trans e

#print axioms instant

inductive Mode (gap : Nat → Nat) : Type where
  | stop (n : Nat) (h : Halt gap n)
  | live (c : CofinalColor (progress gap) true)

def byMode : Mode g → {s : Nat → Bool // realizes a d g s}
  | .stop n h => ⟨_,(haltBuild a d g n h).property.1⟩
  | .live c => progressBuild a d g c

theorem byCases (u : (∃ n, Halt g n) ∨ CofinalColor (progress g) true) :
    ∃ s, realizes a d g s := by
  rcases u with ⟨n,h⟩ | c
  · exact ⟨_, (byMode a d g (.stop n h)).property⟩
  · exact ⟨_, (byMode a d g (.live c)).property⟩

def exampleStop (i : Nat) := if i = 1 then 3 else 0
theorem stop2 : Halt exampleStop 2 := fun _ l => if_neg (Nat.ne_of_gt l)
#eval List.map (byMode 1 2 exampleStop (.stop 2 stop2)).val (List.range 12)

#print axioms plateau
#print axioms haltDec
#print axioms all_lit
#print axioms haltBuild
#print axioms maximal
#print axioms tail_lower
#print axioms halt_iff
#print axioms tail_exact
#print axioms never_lit
#print axioms byMode
#print axioms byCases
#print axioms stop2
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
