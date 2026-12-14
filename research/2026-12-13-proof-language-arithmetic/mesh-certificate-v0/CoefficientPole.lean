import SignedOrderCore
set_option autoImplicit false
namespace CoefficientPole

-- A coefficient can have many encodings. Only zero detection, rather
-- than decidable equality of all encodings, is needed for the search.
structure Rules (C : Type) where
  Z : C → Prop
  eq : C → C → Prop
  add : C → C → C
  prod : C → C → C
  wt : Nat → C → C
  test : ∀ x, Decidable (Z x)
  refl : ∀ x, eq x x
  sym : ∀ {x y}, eq x y → eq y x
  chain : ∀ {x y z}, eq x y → eq y z → eq x z
  equalZeros : ∀ {x y}, Z x → Z y → eq x y
  erase : ∀ {x y}, eq x y → Z y → Z x
  left : ∀ {x y}, Z x → eq (add x y) y
  right : ∀ {x y}, Z y → eq (add x y) x
  absorb : ∀ {x y}, eq x (add x y) → Z y
  leftMul : ∀ {x y}, Z x → Z (prod x y)
  rightMul : ∀ {x y}, Z y → Z (prod x y)
  zeroWt : ∀ {x n}, Z x → Z (wt n x)
  eLeft : ∀ i x y, eq (prod (wt i x) y) (wt i (prod x y))
  eRight : ∀ i x y, eq (prod x (wt i y)) (wt i (prod x y))
  prodEq : ∀ {x y z}, eq x y → eq (prod x z) (prod y z)
  addEq : ∀ {x y z}, eq x y → eq (add x z) (add y z)
  faithful : ∀ {x i j}, ¬Z x → eq (wt i x) (wt j x) → i=j

variable {C : Type}
abbrev Series (C : Type) := Nat → C
def tail (p : Series C) : Series C := fun i => p (i+1)
variable (A : Rules C)
def mul (p q : Series C) : Series C
  | 0 => A.prod (p 0) (q 0)
  | n+1 => A.add (A.prod (p 0) (q (n+1))) (mul (tail p) q n)

def euler (p : Series C) : Series C := fun n => A.wt n (p n)
def Vanish (p : Series C) (n : Nat) := ∀ i, i<n → A.Z (p i)
def first (p : Series C) : Nat → Nat
  | 0 => 0
  | n+1 => @ite _ (A.Z (p 0)) (A.test _) (first (tail p) n+1) 0

variable {p q r : Series C} {i j k n : Nat}

theorem scan (p : Series C) (n : Nat) :
    first A p n ≤ n ∧ Vanish A p (first A p n) ∧
    (first A p n=n ∨ ¬A.Z (p (first A p n))) := by
  induction n generalizing p with
  | zero =>
    exact ⟨Nat.le_refl _,fun k h => False.elim (Nat.not_lt_zero k h),.inl rfl⟩
  | succ n ih =>
    rw [first]
    letI := A.test (p 0)
    by_cases h : A.Z (p 0)
    · rw [if_pos h]
      obtain ⟨a,b,c⟩ := ih (tail p)
      refine ⟨Nat.succ_le_succ a,?_,c.imp (fun e => congrArg Nat.succ e) (fun e => e)⟩
      intro k t
      cases k with
      | zero => exact h
      | succ k => exact b k (Nat.lt_of_succ_lt_succ t)
    rw [if_neg h]
    exact ⟨Nat.zero_le _,fun k t => False.elim (Nat.not_lt_zero k t),.inr h⟩

variable {A}
theorem zeroL (v : Vanish A p i) (q : Series C) : Vanish A (mul A p q) i := by
  induction i generalizing p with
  | zero => exact fun k h => False.elim (Nat.not_lt_zero k h)
  | succ i ih =>
    have z := v 0 (Nat.zero_lt_succ i)
    have b : Vanish A (tail p) i := fun k h => v _ (Nat.succ_lt_succ h)
    intro k h
    cases k with
    | zero => exact A.leftMul z
    | succ k => exact A.erase (A.left (A.leftMul z)) (ih b k (Nat.lt_of_succ_lt_succ h))

theorem zeroR (v : Vanish A q j) (p : Series C) : Vanish A (mul A p q) j := by
  intro k h
  induction k generalizing p with
  | zero => exact A.rightMul (v 0 h)
  | succ k ih =>
    exact A.erase (A.left (A.rightMul (v _ h))) (ih (tail p) (Nat.lt_trans (Nat.lt_succ_self _) h))

theorem leading (f : Vanish A p i) (g : Vanish A q j) :
    Vanish A (mul A p q) (i+j) ∧ A.eq (mul A p q (i+j)) (A.prod (p i) (q j)) := by
  induction i generalizing p with
  | zero =>
    rw [Nat.zero_add]
    refine ⟨zeroR g _,?_⟩
    cases j with
    | zero => exact A.refl _
    | succ j => exact A.right (zeroR g (tail p) j (Nat.lt_succ_self _))
  | succ i ih =>
    have z := f 0 (Nat.zero_lt_succ i)
    have b : Vanish A (tail p) i := fun k h => f _ (Nat.succ_lt_succ h)
    obtain ⟨v,h⟩ := ih b
    rw [Nat.succ_add]
    constructor
    · intro k s
      cases k with
      | zero => exact A.leftMul z
      | succ k => exact A.erase (A.left (A.leftMul z)) (v k (Nat.lt_of_succ_lt_succ s))
    exact A.chain (A.left (A.leftMul z)) h

theorem vanishE (f : Vanish A p i) : Vanish A (euler A p) i :=
  fun k h => A.zeroWt (f k h)

#print axioms scan
#print axioms zeroL
#print axioms zeroR
#print axioms leading
#print axioms vanishE

def Pass (A : Rules C) (p q r : Series C) (k : Nat) :=
  A.eq (mul A (euler A p) q k)
    (A.add (mul A p (euler A q) k) (mul A (mul A q q) r k))

-- Only these two products can matter at the candidate first failure.
def Guard (A : Rules C) (x y z : C) (i j : Nat) :=
  (i<j → ¬A.Z (A.prod x y)) ∧
  (i=j → ¬A.Z (A.prod (A.prod y y) z))

theorem lower (f : Vanish A p i) (g : Vanish A q j) (h : i≤j) (r : Series C)
    (e : k<i+j) : Pass A p q r k := by
  have b := Nat.lt_of_lt_of_le e (Nat.add_le_add_right h j)
  exact A.equalZeros ((leading (vanishE f) g).1 k e)
    (A.erase (A.right (zeroL (leading g g).1 r k b)) ((leading f (vanishE g)).1 k e))

theorem mismatch (f : Vanish A p i) (g : Vanish A q j) (h : i≤j)
    (v : Guard A (p i) (q j) (r 0) i j) : ¬Pass A p q r (i+j) := by
  intro t
  have l := A.chain (leading (vanishE f) g).2 (A.eLeft i (p i) (q j))
  have u := A.chain (leading f (vanishE g)).2 (A.eRight j (p i) (q j))
  have e := A.chain (A.sym l) (A.chain t (A.addEq u))
  rcases Nat.eq_or_lt_of_le h with z|z
  · subst i
    have d := (leading (leading g g).1
      (show Vanish A r 0 from fun k h => False.elim (Nat.not_lt_zero k h))).2
    rw [Nat.add_zero] at d
    exact v.2 rfl (A.erase (A.sym (A.chain d (A.prodEq (leading g g).2))) (A.absorb e))
  have j' := Nat.add_lt_add_right z j
  exact Nat.ne_of_lt z (A.faithful (v.1 z) (A.chain e (A.right (zeroL (leading g g).1 r _ j'))))

def witness (A : Rules C) (p q : Series C) (n : Nat) :=
  first A p (first A q n) + first A q n

def Failure (A : Rules C) (p q r : Series C) (n : Nat) :=
  witness A p q n ≤ n+n ∧
    (∀ k, k<witness A p q n → Pass A p q r k) ∧
    ¬Pass A p q r (witness A p q n)

theorem certificate (p q r : Series C) (n : Nat)
    (v : let j := first A q n; let i := first A p j; Guard A (p i) (q j) (r 0) i j) :
    Failure A p q r n := by
  obtain ⟨jn,g,_⟩ := scan A q n
  obtain ⟨ij,f,_⟩ := scan A p (first A q n)
  exact ⟨Nat.add_le_add (Nat.le_trans ij jn) jn,
    fun k h => lower f g ij r h,mismatch f g ij v⟩

def Domain (A : Rules C) := ∀ x y, ¬A.Z x → ¬A.Z y → ¬A.Z (A.prod x y)

theorem domain (d : Domain A) (p : Series C) (u : ¬A.Z (q n)) (w : ¬A.Z (r 0)) :
    Failure A p q r n := by
  obtain ⟨_,_,b⟩ := scan A q n
  obtain ⟨_,_,e⟩ := scan A p (first A q n)
  have v : ¬A.Z (q (first A q n)) := b.elim (fun t => t.symm ▸ u) id
  exact certificate _ _ _ _ ⟨fun h => d _ _ (e.resolve_left (Nat.ne_of_lt h)) v,
    fun _ => d _ _ (d _ _ v v) w⟩


-- Sharp even with zero divisors. At this precise degree the indicated
-- nonzero product is necessary as well as sufficient.
theorem iff_guard (p q r : Series C) (n : Nat) :
    Failure A p q r n ↔
      (let j := first A q n; let i := first A p j; Guard A (p i) (q j) (r 0) i j) := by
  refine ⟨?_,certificate _ _ _ _⟩
  intro u
  obtain ⟨_,g,_⟩ := scan A q n
  obtain ⟨ij,f,_⟩ := scan A p (first A q n)
  let j := first A q n
  let i := first A p j
  have l := A.chain (leading (vanishE f) g).2 (A.eLeft i (p i) (q j))
  have v := A.chain (leading f (vanishE g)).2 (A.eRight j (p i) (q j))
  have contradict (z : A.eq (A.wt i (A.prod (p i) (q j))) (A.wt j (A.prod (p i) (q j))))
      (b : A.Z (mul A (mul A q q) r (i+j))) : False :=
    u.2.2 (A.chain l (A.chain z (A.chain (A.sym v) (A.sym (A.right b)))))
  constructor
  · intro h b
    exact contradict (A.equalZeros (A.zeroWt b) (A.zeroWt b))
      (zeroL (leading g g).1 r _ (Nat.add_lt_add_right h j))
  intro h b
  change i=j at h
  have d := (leading (leading g g).1
      (show Vanish A r 0 from fun k h => False.elim (Nat.not_lt_zero k h))).2
  rw [Nat.add_zero] at d
  apply contradict
  · rw [h];exact A.refl _
  rw [h]
  exact A.erase (A.chain d (A.prodEq (leading g g).2)) b

#print axioms iff_guard
#print axioms lower
#print axioms mismatch
#print axioms certificate
#print axioms domain
end CoefficientPole
