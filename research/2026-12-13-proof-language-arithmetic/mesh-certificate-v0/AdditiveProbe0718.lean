namespace AdditiveProbe0718

inductive Expr where
  | z
  | s (e : Expr)
  | v (i : Nat)
  | a (x y : Expr)

def value (ρ : Nat → Nat) : Expr → Nat
  | .z => 0
  | .s e => value ρ e + 1
  | .v i => ρ i
  | .a x y => value ρ x + value ρ y

def base (e : Expr) : Nat := value (fun _ => 0) e

def mult (i : Nat) : Expr → Nat
  | .z => 0
  | .s e => mult i e
  | .v j => if i=j then 1 else 0
  | .a x y => mult i x + mult i y

def sizeBound : Expr → Nat
  | .z => 0
  | .s e => sizeBound e
  | .v i => i+1
  | .a x y => max (sizeBound x) (sizeBound y)

def dot (ρ c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => dot ρ c n + c n * ρ n

theorem dot_zero (ρ : Nat → Nat) (n : Nat) : dot ρ (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, ih]

theorem dot_plus (ρ c d : Nat → Nat) (n : Nat) :
    dot ρ (fun i => c i+d i) n = dot ρ c n + dot ρ d n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, ih, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem dot_unit (ρ : Nat → Nat) (j n : Nat) :
    dot ρ (fun i => if i=j then 1 else 0) n = if j<n then ρ j else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    by_cases h : n=j
    · subst j
      simp [dot, ih, Nat.lt_succ_self]
    · have hh : (j < n+1) ↔ j < n := ⟨fun k => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k) (Ne.symm h), fun k => Nat.lt.step k⟩
      simp [dot, ih, h, hh]

theorem formula (ρ : Nat → Nat) (e : Expr) (n : Nat) (h : sizeBound e ≤ n) :
    value ρ e = base e + dot ρ (fun i => mult i e) n := by
  induction e with
  | z => simp [value, base, mult, dot_zero]
  | v j => simp [value, base, mult, dot_unit, Nat.lt_of_succ_le h]
  | s e ih =>
    dsimp [sizeBound] at h
    simp [value, base, mult, ih h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | a x y ihx ihy =>
    have hx := ihx (Nat.le_trans (Nat.le_max_left _ _) h)
    have hy := ihy (Nat.le_trans (Nat.le_max_right _ _) h)
    simp only [value, hx,hy,mult,dot_plus]
    change _ = (base x + base y) + _
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def probe (j i : Nat) : Nat := if j=i then 1 else 0

theorem evalProbe (e : Expr) (j : Nat) : value (probe j) e = base e + mult j e := by
  induction e with
  | z => rfl
  | v i => simp [value,base,probe,mult]
  | s e ih =>
    change value (probe j) e + 1 = (base e + 1) + mult j e
    rw [ih]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | a x y hx hy =>
    change value (probe j) x + value (probe j) y = (base x+base y)+(mult j x+mult j y)
    rw [hx,hy]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem dot_ext_bounded (ρ c d : Nat → Nat) (n : Nat) (h : ∀ i, i<n → c i=d i) :
    dot ρ c n = dot ρ d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [dot, ih (fun i hi => h i (Nat.lt.step hi)),h n (Nat.lt_succ_self n)]

theorem finite_probes (x y : Expr) :
    (∀ ρ, value ρ x = value ρ y) ↔
    (base x = base y ∧ ∀ i, i < max (sizeBound x) (sizeBound y) →
      value (probe i) x = value (probe i) y) := by
  constructor
  · intro h
    exact ⟨h (fun _ => 0),fun i _ => h (probe i)⟩
  · rintro ⟨hb, hp⟩ ρ
    let n := max (sizeBound x) (sizeBound y)
    rw [formula ρ x n (Nat.le_max_left _ _), formula ρ y n (Nat.le_max_right _ _),hb]
    congr 1
    apply dot_ext_bounded
    intro i hi
    have he := hp i hi
    rw [evalProbe,evalProbe,hb] at he
    exact Nat.add_left_cancel he

#print axioms formula
#print axioms finite_probes
end AdditiveProbe0718
