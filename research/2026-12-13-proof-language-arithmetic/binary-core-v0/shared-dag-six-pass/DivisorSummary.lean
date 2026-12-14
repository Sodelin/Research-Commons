import Std
namespace CompressedDivisibility

/-- A tape is in evaluation order; references are relative to the latest prior node. -/
inductive Gate
  | literal (n : Nat)
  | add (i j : Nat)
  | mul (i j : Nat)

def exact (get : Nat → Nat) : Gate → Nat
  | .literal n => n
  | .add i j => get i + get j
  | .mul i j => get i * get j

def residue (d : Nat) (get : Nat → Nat) : Gate → Nat
  | .literal n => n % d
  | .add i j => (get i + get j) % d
  | .mul i j => (get i * get j) % d

def execute {G : Type} (emit : (Nat → Nat) → G → Nat) (default : Nat)
    (state : List Nat) : List G → List Nat
  | [] => state
  | row::rows => execute emit default ((emit (fun i => state.getD i default) row)::state) rows

theorem getD_map (f : Nat → Nat) (a : Nat) (xs : List Nat) (i : Nat) :
    (xs.map f).getD i (f a) = f (xs.getD i a) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem execute_shadow {G : Type} (f : Nat → Nat)
    (emit observe : (Nat → Nat) → G → Nat)
    (h : ∀ row (g k : Nat → Nat), (∀ i, k i = f (g i)) →
      observe k row = f (emit g row))
    (default : Nat) (state : List Nat) (rows : List G) :
    execute observe (f default) (state.map f) rows =
      (execute emit default state rows).map f := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rows ih =>
    rw [execute, execute]
    rw [h row (fun i => state.getD i default) _ (getD_map _ _ _)]
    exact ih (_ :: _)

theorem residue_gate (d : Nat) (row : Gate) (g k : Nat → Nat)
    (h : ∀ i, k i = g i % d) :
    residue d k row = exact g row % d := by
  cases row with
  | literal n => rfl
  | add i j => exact Eq.trans (by simp only [residue,h]) (Nat.add_mod _ _ _).symm
  | mul i j => exact Eq.trans (by simp only [residue,h]) (Nat.mul_mod _ _ _).symm

theorem all_residues_exact (d : Nat) (rows : List Gate) :
    execute (residue d) 0 [] rows =
      (execute exact 0 [] rows).map (fun n => n % d) := by
  simpa only [List.map_nil, Nat.zero_mod] using
    (execute_shadow (fun n => n % d) exact (residue d) (residue_gate d) 0 [] rows)

theorem gcd_product_summary (d x y : Nat) :
    d.gcd (x*y) = d.gcd (d.gcd x * d.gcd y) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.gcd_mul_dvd_mul_gcd _ _ _)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))

def finishMul (d x : Nat) : Nat := d/(d.gcd x)

theorem finishMul_works (d x : Nat) : d ∣ x * finishMul d x := by
  apply Nat.dvd_gcd_mul_iff_dvd_mul.mp
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left d x)).symm ▸ Nat.dvd_refl _

theorem mul_completion_reveals (d x y : Nat) (hd : 0<d)
    (h : d ∣ y * finishMul d x) : d.gcd x ∣ d.gcd y := by
  have hdiv : d.gcd x * finishMul d x = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d x)
  have kpos : 0<finishMul d x := Nat.pos_of_ne_zero (fun hz => by
    rw [hz,Nat.mul_zero] at hdiv
    exact (Nat.ne_of_gt hd) hdiv.symm)
  apply Nat.dvd_of_mul_dvd_mul_right kpos
  rw [hdiv]
  exact Nat.dvd_gcd_mul_iff_dvd_mul.mpr h

theorem mul_completion_exact (d x y : Nat) (hd : 0<d) :
    (∀ t, (d ∣ x*t) ↔ d ∣ y*t) ↔ d.gcd x = d.gcd y := by
  constructor
  · intro h
    exact Nat.dvd_antisymm (mul_completion_reveals d x y hd ((h _).mp (finishMul_works _ _)))
      (mul_completion_reveals d y x hd ((h _).mpr (finishMul_works _ _)))
  · intro h t
    rw [←Nat.dvd_gcd_mul_iff_dvd_mul (n:=x), ←Nat.dvd_gcd_mul_iff_dvd_mul (n:=y), h]

def finishAdd (d x : Nat) : Nat := d - x % d

theorem finishAdd_works (d x : Nat) (hd : 0<d) : d ∣ x + finishAdd d x := by
  rw [Nat.dvd_iff_mod_eq_zero, ←Nat.mod_add_mod x d (finishAdd d x)]
  rw [finishAdd,Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt x hd)),Nat.mod_self]

theorem add_completion_reveals (d x y : Nat) (hd : 0<d)
    (h : d ∣ y + finishAdd d x) : x % d = y % d := by
  have hx := Nat.mod_lt x hd
  have hy := Nat.mod_lt y hd
  have hh : d ∣ y % d + finishAdd d x := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd h
  obtain ⟨k,hk⟩ := hh
  have hpos : 0<y%d+finishAdd d x := by unfold finishAdd; omega
  have hcap : y%d+finishAdd d x<d+d := by unfold finishAdd; omega
  have hk0 : k≠0 := by intro e; rw [e,Nat.mul_zero] at hk; omega
  have hk2 : k<2 := by
    apply Nat.lt_of_not_ge
    intro kbad
    have h2 := Nat.mul_le_mul_left d kbad
    rw [←hk] at h2
    omega
  have h1 : k=1 := by omega
  rw [h1,Nat.mul_one,finishAdd] at hk
  omega

theorem add_completion_exact (d x y : Nat) (hd : 0<d) :
    (∀ t, (d ∣ x+t) ↔ d ∣ y+t) ↔ x%d=y%d := by
  constructor
  · intro h
    exact add_completion_reveals d x y hd ((h _).mp (finishAdd_works _ _ hd))
  · intro h t
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod x t d,Nat.add_mod y t d,h]

def SignedMultiple (d p n : Nat) : Prop :=
  ∃ k, p = n + d*k ∨ n = p + d*k

theorem signed_multiple_iff_same_residue (d p n : Nat) :
    SignedMultiple d p n ↔ p%d=n%d := by
  constructor
  · rintro ⟨k,e|e⟩
    · simp only [e,Nat.add_mul_mod_self_left]
    · simpa only [e,Nat.add_mul_mod_self_left]
  · intro h
    have hp := Nat.mod_add_div p d
    have hn := Nat.mod_add_div n d
    by_cases hc : n/d≤p/d
    · refine ⟨p/d-n/d,Or.inl ?_⟩
      have sum := Nat.add_sub_of_le hc
      calc
        p = p%d+d*(p/d) := hp.symm
        _ = n%d+d*(n/d+(p/d-n/d)) := by rw [h,sum]
        _ = n+d*(p/d-n/d) := by rw [Nat.mul_add,←Nat.add_assoc,hn]
    · refine ⟨n/d-p/d,Or.inr ?_⟩
      have sum := Nat.add_sub_of_le (Nat.le_of_not_ge hc)
      calc
        n = n%d+d*(n/d) := hn.symm
        _ = p%d+d*(p/d+(n/d-p/d)) := by rw [h,sum]
        _ = p+d*(n/d-p/d) := by rw [Nat.mul_add,←Nat.add_assoc,hp]

inductive ProductGate
  | literal (n : Nat)
  | mul (i j : Nat)

def exactProduct (get : Nat → Nat) : ProductGate → Nat
  | .literal n => n
  | .mul i j => get i * get j

def divisorStock (d : Nat) (get : Nat → Nat) : ProductGate → Nat
  | .literal n => d.gcd n
  | .mul i j => d.gcd (get i * get j)

theorem divisor_stock_gate (d : Nat) (row : ProductGate) (g k : Nat → Nat)
    (h : ∀ i, k i = d.gcd (g i)) :
    divisorStock d k row = d.gcd (exactProduct g row) := by
  cases row with
  | literal n => rfl
  | mul i j =>
    simp only [divisorStock,exactProduct,h]
    exact (gcd_product_summary _ _ _).symm

theorem all_divisor_stocks_exact (d : Nat) (rows : List ProductGate) :
    execute (divisorStock d) d [] rows =
      (execute exactProduct 0 [] rows).map (d.gcd ·) := by
  simpa only [List.map_nil,Nat.gcd_zero_right] using
    (execute_shadow (d.gcd ·) exactProduct (divisorStock d) (divisor_stock_gate d) 0 [] rows)

theorem gcd_stock_cannot_handle_addition :
    (4:Nat).gcd 1=(4:Nat).gcd 3 ∧ ¬ (4:Nat)∣(1+1) ∧ (4:Nat)∣(3+1) := by
  decide


end CompressedDivisibility
#print axioms CompressedDivisibility.all_residues_exact
#print axioms CompressedDivisibility.gcd_product_summary
#print axioms CompressedDivisibility.mul_completion_exact
#print axioms CompressedDivisibility.add_completion_exact
#print axioms CompressedDivisibility.signed_multiple_iff_same_residue

#print axioms CompressedDivisibility.all_divisor_stocks_exact
#print axioms CompressedDivisibility.gcd_stock_cannot_handle_addition
