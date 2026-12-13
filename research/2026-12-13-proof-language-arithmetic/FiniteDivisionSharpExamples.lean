import Init

namespace FiniteProofActions

def run {A : Type} (f : A → A) (x : A) : Nat → A
  | 0 => x
  | n+1 => f (run f x n)

def Obs (M n m : Nat) : Prop :=
  ∀ (f : Fin M → Fin M) (x : Fin M), run f x n = run f x m

private theorem erase_one {A : Type} [BEq A] [LawfulBEq A]
    (a : A) (l : List A) (h : a ∈ l) : (l.erase a).length+1 = l.length := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases hb : b == a
    · have he : b=a := eq_of_beq hb
      subst b
      rw [List.erase_cons_head]
      rfl
    · have he : b≠a := fun E => hb (E.symm ▸ beq_self_eq_true b)
      have ht : a ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      rw [List.erase_cons_tail hb]
      simp only [List.length_cons]
      have e := ih ht
      omega

private theorem erase_keeps_other {A : Type} [BEq A] [LawfulBEq A]
    (a x : A) (l : List A) (hne : x≠a) (h : x ∈ l) : x ∈ l.erase a := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases hb : b == a
    · have he : b=a := eq_of_beq hb
      subst b
      rw [List.erase_cons_head]
      exact (List.mem_cons.mp h).resolve_left hne
    · rw [List.erase_cons_tail hb]
      rcases List.mem_cons.mp h with e | h
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem finite_roster_bound {A : Type} [BEq A] [LawfulBEq A]
    (f : Nat → A) (n : Nat) (l : List A)
    (hs : ∀ i j, i < j → j < n → f i ≠ f j)
    (hm : ∀ i, i < n → f i ∈ l) :
    n ≤ l.length := by
  induction n generalizing l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hex := hm n (Nat.lt_succ_self n)
    have len := erase_one (f n) l hex
    have h := ih (l.erase (f n))
      (fun i j hij hj => hs i j hij (by omega))
      (fun i hi => erase_keeps_other (f n) (f i) l (hs i n hi (Nat.lt_succ_self n)) (hm i (by omega)))
    omega

private theorem mem_carrier {M : Nat} (i : Fin M) : i ∈ List.finRange M := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val, (by simp), ?_⟩
  apply Fin.ext
  simp

theorem collision (M : Nat) (f : Nat → Fin M) :
    ∃ a b : Nat, a < b ∧ b ≤ M ∧ f a = f b := by
  let l := List.finRange (M+1)
  let test := fun (i j : Fin (M+1)) => decide (i.val < j.val ∧ f i.val = f j.val)
  cases h : l.any (fun i => l.any (test i)) with
  | true =>
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
    obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
    have E := of_decide_eq_true hj
    exact ⟨i.val,j.val,E.1,Nat.le_of_lt_succ j.isLt,E.2⟩
  | false =>
    have hsep : ∀ i j, i < j → j < M+1 → f i ≠ f j := by
      intro i j hij hj heq
      let ix : Fin (M+1) := ⟨i,by omega⟩
      let jx : Fin (M+1) := ⟨j,hj⟩
      have T : l.any (fun i => l.any (test i)) = true := List.any_eq_true.mpr
        ⟨ix, mem_carrier ix, List.any_eq_true.mpr
           ⟨jx, mem_carrier jx, decide_eq_true ⟨hij,heq⟩⟩⟩
      rw [h] at T
      cases T
    have hlen := finite_roster_bound f (M+1) (List.finRange M) hsep (fun i _ => mem_carrier (f i))
    rw [List.length_finRange] at hlen
    exact False.elim (Nat.not_succ_le_self M hlen)

private theorem replay {A : Type} (f : A → A) (x : A) (a b : Nat)
    (h : run f x a = run f x b) (k : Nat) :
    run f x (a+k) = run f x (b+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg f ih

private theorem lasso {A : Type} (f : A → A) (x : A) (a b r : Nat)
    (hab : a < b) (hr : a ≤ r) (h : run f x a = run f x b) :
    run f x r = run f x (r+(b-a)) := by
  have e := replay f x a b h (r-a)
  have L : a+(r-a)=r := by omega
  have R : b+(r-a)=r+(b-a) := by omega
  rw [L,R] at e
  exact e

private theorem lasso_mul {A : Type} (f : A → A) (x : A) (a b r : Nat)
    (hab : a < b) (hr : a ≤ r) (h : run f x a = run f x b) (k : Nat) :
    run f x r = run f x (r+(b-a)*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (lasso f x a b (r+(b-a)*k) hab (by omega) h)

def clockLCM : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (clockLCM n) (n+1)

theorem common_iff (M z : Nat) :
    clockLCM M ∣ z ↔ ∀ d, 0 < d → d ≤ M → d ∣ z := by
  induction M with
  | zero =>
    constructor
    · intro _ d hd hle; omega
    · intro _; exact Nat.one_dvd _
  | succ M ih =>
    constructor
    · intro h d hd hle
      by_cases hM : d ≤ M
      · exact (ih.mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h)) d hd hM
      · have e : d=M+1 := by omega
        subst d
        exact Nat.dvd_trans (Nat.dvd_lcm_right _ _) h
    · intro h
      exact Nat.lcm_dvd (ih.mpr (fun d hd hdM => h d hd (by omega)))
        (h (M+1) (by omega) (by omega))

def chain {M : Nat} (hM : 0 < M) (a : Fin M) : Fin M :=
  ⟨min (a.val+1) (M-1), by omega⟩

def cycle {M d : Nat} (hd : 0 < d) (hle : d ≤ M) (a : Fin M) : Fin M :=
  ⟨(a.val+1)%d, Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) hle⟩

def seed {M : Nat} (hM : 0 < M) : Fin M := ⟨0,hM⟩

theorem chain_runs {M : Nat} (hM : 0 < M) (n : Nat) :
    (run (chain hM) (seed hM) n).val = min n (M-1) := by
  induction n with
  | zero => simp [run, seed]
  | succ n ih =>
    change min ((run (chain hM) (seed hM) n).val+1) (M-1) = _
    rw [ih]
    omega

theorem cycle_runs {M d : Nat} (hd : 0 < d) (hle : d ≤ M) (n : Nat) :
    (run (cycle hd hle) (seed (Nat.lt_of_lt_of_le hd hle)) n).val = n%d := by
  induction n with
  | zero => simp [run, seed]
  | succ n ih =>
    change (((run (cycle hd hle) (seed (Nat.lt_of_lt_of_le hd hle)) n).val)+1)%d = _
    rw [ih,Nat.mod_add_mod]

private theorem dvd_gap {d n m : Nat} (h : n ≤ m) (e : n%d=m%d) : d ∣ m-n := by
  by_cases hd : d=0
  · subst d
    simp at e
    simp [e]
  have hd' : 0 < d := by omega
  have hq : n/d ≤ m/d := (Nat.le_div_iff_mul_le hd').mpr (Nat.le_trans (Nat.div_mul_le_self _ _) h)
  let k := m/d-n/d
  have add : n/d+k=m/d := by dsimp [k]; omega
  have prod : d*(n/d)+d*k=d*(m/d) := by rw [← Nat.mul_add, add]
  refine ⟨k, ?_⟩
  have hn := Nat.mod_add_div n d
  have hm := Nat.mod_add_div m d
  omega

/-- Ordered exact classification; swapping the input names handles the reverse order. -/
theorem finite_obs_iff {M n m : Nat} (hM : 0 < M) (hnm : n ≤ m) :
    Obs M n m ↔ n=m ∨ (M-1 ≤ n ∧ clockLCM M ∣ m-n) := by
  constructor
  · intro h
    by_cases heq : n=m
    · exact Or.inl heq
    · right
      constructor
      · have E := congrArg Fin.val (h (chain hM) (seed hM))
        rw [chain_runs,chain_runs] at E
        omega
      · apply (common_iff M (m-n)).mpr
        intro d hd hle
        have E := congrArg Fin.val (h (cycle hd hle) (seed (Nat.lt_of_lt_of_le hd hle)))
        rw [cycle_runs,cycle_runs] at E
        exact dvd_gap hnm E
  · intro h f x
    cases h with
    | inl heq => rw [heq]
    | inr h =>
      obtain ⟨a,b,hab,hb,heq⟩ := collision M (run f x)
      have ha : a ≤ n := by omega
      have hd : 0 < b-a := by omega
      have hdM : b-a ≤ M := by omega
      obtain ⟨k,hk⟩ := (common_iff M (m-n)).mp h.2 (b-a) hd hdM
      have E : n+(b-a)*k=m := by omega
      rw [← E]
      exact lasso_mul f x a b n hab ha heq k

#print axioms collision
#print axioms common_iff
#print axioms chain_runs
#print axioms cycle_runs
#print axioms finite_obs_iff
end FiniteProofActions


namespace FiniteProofActions.Division

open FiniteProofActions

private theorem period_pos (M : Nat) : 0 < clockLCM M := by
  induction M with
  | zero => decide
  | succ M ih =>
    change 0 < Nat.lcm (clockLCM M) (M+1)
    rw [Nat.lcm]
    have hp : 0 < clockLCM M * (M+1) := Nat.mul_pos ih (Nat.succ_pos M)
    have hg : 0 < Nat.gcd (clockLCM M) (M+1) := Nat.gcd_pos_of_pos_left _ ih
    apply (Nat.le_div_iff_mul_le hg).mpr
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.gcd_le_left _ ih) (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))

def ObsBool (n m : Nat) : Prop :=
  ∀ (f : Bool → Bool) (x : Bool), run f x n = run f x m

private def toFin : Bool → Fin 2
  | false => 0
  | true => 1

private def ofFin (v : Fin 2) : Bool := v.val == 1

private theorem bool_round (a : Bool) : ofFin (toFin a) = a := by cases a <;> rfl

private theorem fin_round (a : Fin 2) : toFin (ofFin a) = a := by
  apply Fin.ext
  rcases a with ⟨a,ha⟩
  rcases a with _ | a
  · rfl
  rcases a with _ | a
  · rfl
  · omega

private theorem run_natural {A B : Type} (T : A → B) (f : A→A) (g : B→B) (h : ∀ x, T (f x)= g (T x)) (x : A) (n : Nat) :
    T (run f x n) = run g (T x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T (f (run f x n)) = g (run g (T x) n)
    rw [h,ih]

theorem bool_equiv_fin (n m : Nat) : ObsBool n m ↔ Obs 2 n m := by
  constructor
  · intro h f x
    let g := fun b => ofFin (f (toFin b))
    have E := h g (ofFin x)
    have H : ∀ b, toFin (g b)=f (toFin b) := fun b => fin_round _
    have E' := congrArg toFin E
    rw [run_natural toFin g f H,run_natural toFin g f H,fin_round] at E'
    exact E'
  · intro h f x
    let g := fun v => toFin (f (ofFin v))
    have E := h g (toFin x)
    have H : ∀ v, ofFin (g v)=f (ofFin v) := fun v => bool_round _
    have E' := congrArg ofFin E
    rw [run_natural ofFin g f H,run_natural ofFin g f H,bool_round] at E'
    exact E'

private theorem bool_classify {n m : Nat} (h : n ≤ m) :
    ObsBool n m ↔ n=m ∨ (1≤n ∧ 2 ∣ m-n) := by
  rw [bool_equiv_fin]
  exact finite_obs_iff (by decide) h

private theorem bool_gap {n h : Nat} (H : ObsBool n (n+h)) : 2 ∣ h := by
  rcases (bool_classify (by omega)).mp H with HE | ⟨_,HD⟩
  · have e : h=0 := by omega
    rw [e]
    exact Nat.dvd_zero _
  · have e : (n+h)-n=h := by omega
    rwa [e] at HD

def Respects (M g : Nat) : Prop :=
  ∀ n m, n ≤ m → Obs M n m → ObsBool (n/g) (m/g)

theorem fixed_division_criterion {M g : Nat} (hM : 0 < M) (hg : 0 < g) :
    Respects M g ↔ g ≤ M-1 ∧ (2*g) ∣ clockLCM M := by
  let T := M-1
  let P := clockLCM M
  have hP : 0 < P := period_pos M
  change Respects M g ↔ g ≤ T ∧ (2*g) ∣ P
  constructor
  · intro H
    have gT : g ≤ T := by
      by_cases hh : g ≤ T
      · exact hh
      · let z := T + P*g
        have htz : T ≤ z := by dsimp [z]; omega
        have hgz : g ≤ z := by
          have a := Nat.le_mul_of_pos_left g hP
          dsimp [z]
          omega
        have E : z-T = P*g := by dsimp [z]; omega
        have O : Obs M T z := (finite_obs_iff hM htz).mpr
          (Or.inr ⟨Nat.le_refl _, E.symm ▸ Nat.dvd_mul_right P g⟩)
        have B := H T z htz O
        have ht : T/g=0 := Nat.div_eq_of_lt (by omega)
        rw [ht] at B
        have h1 : 1 ≤ z/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa using hgz)
        have BI := (bool_classify (show 0≤z/g from Nat.zero_le _)).mp B
        omega
    refine ⟨gT, ?_⟩
    let a := T+1
    let n := g*a
    have htn : T ≤ n := by
      have HN := Nat.le_mul_of_pos_left a hg
      dsimp [n,a] at *
      omega
    have hbase : ∀ v, T ≤ v → Obs M v (v+P) := by
      intro v hv
      apply (finite_obs_iff hM (by omega)).mpr
      right
      refine ⟨hv,?_⟩
      have E : v+P-v = P := by omega
      rw [E]
      exact Nat.dvd_refl _
    have H0 := H n (n+P) (by omega) (hbase n htn)
    have n_div : n/g = a := Nat.mul_div_right _ hg
    have np_div : (n+P)/g = a+P/g := Nat.mul_add_div hg _ _
    rw [n_div,np_div] at H0
    have evenQ : 2 ∣ P/g := bool_gap H0
    have zeroR : P%g=0 := by
      by_cases hz : P%g=0
      · exact hz
      · have ltR := Nat.mod_lt P hg
        let v := n+(g-1)
        have H1 := H v (v+P) (by omega) (hbase v (by dsimp [v]; omega))
        have div_v : v/g = a := by
          change (g*a+(g-1))/g=_
          rw [Nat.mul_add_div hg, Nat.div_eq_of_lt (by omega : g-1 < g), Nat.add_zero]
        have eP := Nat.mod_add_div P g
        have norm : v+P = g*(a+P/g) + ((g-1)+P%g) := by
          change (g*a+(g-1))+P = g*(a+P/g) + ((g-1)+P%g)
          simp only [Nat.mul_add]
          omega
        have rdiv : ((g-1)+P%g)/g=1 := by
          apply Nat.div_eq_of_lt_le <;> simp <;> omega
        have div_vp : (v+P)/g=a+(P/g+1) := by
          rw [norm,Nat.mul_add_div hg,rdiv,Nat.add_assoc]
        rw [div_v,div_vp] at H1
        have oddQ := bool_gap H1
        omega
    obtain ⟨b,eB⟩ := evenQ
    refine ⟨b,?_⟩
    have eP := Nat.mod_add_div P g
    rw [zeroR,Nat.zero_add,eB] at eP
    calc
      P = g*(2*b) := eP.symm
      _ = (2*g)*b := by rw [← Nat.mul_assoc,Nat.mul_comm g 2]
  · rintro ⟨hT, hlcm⟩ n m hnm H
    rcases (finite_obs_iff hM hnm).mp H with eql | ⟨hn,hd⟩
    · intro f x; rw [eql]
    · have hh : (2*g)∣m-n := Nat.dvd_trans hlcm hd
      obtain ⟨k,hk⟩ := hh
      have Hm : m=n+g*(2*k) := by
        rw [← Nat.mul_assoc,Nat.mul_comm g 2,← hk]
        omega
      have hdv : m/g=n/g+2*k := by
        rw [Hm,Nat.add_mul_div_left _ _ hg]
      have hq : 1 ≤ n/g := (Nat.le_div_iff_mul_le hg).mpr (by omega)
      apply (bool_classify (by omega : n/g ≤ m/g)).mpr
      right
      refine ⟨hq,?_⟩
      rw [hdv]
      have E : n/g + 2*k - n/g=2*k := by omega
      rw [E]
      exact Nat.dvd_mul_right _ _

#print axioms bool_equiv_fin
#print axioms fixed_division_criterion
end FiniteProofActions.Division

namespace FiniteProofActions.Division
open FiniteProofActions

abbrev Numeral (A : Type) := (A → A) → A → A
def numeral {A : Type} (n : Nat) : Numeral A := fun f x => run f x n
def Pointwise {A : Type} (u v : Numeral A) : Prop := ∀ f x, u f x=v f x
def Implementer (M g : Nat) : Prop :=
  ∃ H : Numeral (Fin M) → Numeral Bool,
    (∀ u v, Pointwise u v → Pointwise (H u) (H v)) ∧
    ∀ n, Pointwise (H (numeral n)) (numeral (n/g))

private theorem roster_mem {M : Nat} (a : Fin M) : a ∈ List.finRange M := by
  apply List.mem_iff_getElem.mpr
  refine ⟨a.val, (by simp), ?_⟩
  apply Fin.ext
  simp

private def testCycle {M : Nat} (u : Numeral (Fin M)) (r : Nat) (d : Fin M) : Bool :=
  let dl : d.val+1 ≤ M := Nat.succ_le_of_lt d.isLt
  let dp : 0 < d.val+1 := Nat.succ_pos _
  (u (cycle dp dl) (seed (Nat.lt_of_lt_of_le dp dl))).val == r % (d.val+1)

def probe {M : Nat} (hM : 0 < M) (u : Numeral (Fin M)) (r : Nat) : Bool :=
  ((u (chain hM) (seed hM)).val == min r (M-1)) &&
  (List.finRange M).all (testCycle u r)

private theorem probe_exact {M : Nat} (hM : 0 < M) (n r : Nat) :
    probe hM (numeral n) r = true ↔ Obs M n r := by
  constructor
  · intro H
    rw [probe, Bool.and_eq_true] at H
    have ch : min n (M-1) = min r (M-1) := by
      have E := eq_of_beq H.1
      change (run (chain hM) (seed hM) n).val = _ at E
      rwa [chain_runs] at E
    have cy : ∀ d, 0 < d → d ≤ M → n%d=r%d := by
      intro d hp hl
      let j : Fin M := ⟨d-1, by omega⟩
      have E := eq_of_beq (List.all_eq_true.mp H.2 j (roster_mem j))
      change (run (cycle (Nat.succ_pos _) (Nat.succ_le_of_lt j.isLt))
        (seed (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.succ_le_of_lt j.isLt))) n).val =
          r%(j.val+1) at E
      rw [cycle_runs] at E
      change n % (j.val+1) = r % (j.val+1) at E
      have D : j.val+1=d := by dsimp [j]; omega
      rwa [D] at E
    have ordered : ∀ a b, a≤b → min a (M-1)=min b (M-1) →
        (∀ d, 0<d → d≤M → a%d=b%d) → Obs M a b := by
      intro a b hab hc hcys
      apply (finite_obs_iff hM hab).mpr
      by_cases eql : a=b
      · exact Or.inl eql
      · refine Or.inr ⟨by omega, (common_iff M (b-a)).mpr ?_⟩
        intro d hd hl
        exact dvd_gap hab (hcys d hd hl)
    by_cases Hnr : n≤r
    · exact ordered n r Hnr ch cy
    · exact fun f x => (ordered r n (by omega) ch.symm (fun d hd hl => (cy d hd hl).symm) f x).symm
  · intro H
    rw [probe, Bool.and_eq_true]
    constructor
    · apply beq_of_eq
      change (run (chain hM) (seed hM) n).val = _
      rw [congrArg Fin.val (H (chain hM) (seed hM)),chain_runs]
    · apply List.all_eq_true.mpr
      intro j _
      apply beq_of_eq
      dsimp [testCycle, numeral]
      rw [congrArg Fin.val (H (cycle (Nat.succ_pos j.val) (Nat.succ_le_of_lt j.isLt))
        (seed (Nat.lt_of_lt_of_le (Nat.succ_pos j.val) (Nat.succ_le_of_lt j.isLt)))), cycle_runs]

private def bound (M : Nat) : Nat := M*clockLCM M

private theorem bounded_numeral_probe {M : Nat} (hM : 0 < M) (n : Nat) :
    ∃ r, r<bound M ∧ probe hM (numeral n) r = true := by
  let P := clockLCM M
  let T := M-1
  have hp : 0 < P := period_pos M
  have tot : bound M = T*P+P := by
    change M*P=(M-1)*P+P
    have E : M=(M-1)+1 := by omega
    conv => lhs; rw [E, Nat.add_mul, Nat.one_mul]
  by_cases h : n<T
  · refine ⟨n,?_,(probe_exact hM n n).mpr (fun _ _ => rfl)⟩
    have hn := Nat.le_mul_of_pos_right T hp
    omega
  · let r := n%P + T*P
    have hz := Nat.mod_lt n hp
    refine ⟨r,by dsimp [r]; omega,?_⟩
    have hn := Nat.le_mul_of_pos_right T hp
    have hr : T≤r := by dsimp [r]; omega
    have hc : ∀ d, 0<d → d≤M → n%d=r%d := by
      intro d hd hdl
      have hpdiv := (common_iff M P).mp (Nat.dvd_refl P) d hd hdl
      have hpEq : r%P = n%P := by
        dsimp [r]
        rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
      rw [← Nat.mod_mod_of_dvd n hpdiv,← Nat.mod_mod_of_dvd r hpdiv, hpEq]
    have ordered : ∀ a b, a≤b → T≤a →
        (∀ d, 0<d → d≤M → a%d=b%d) → Obs M a b := by
      intro a b hle ha hd
      apply (finite_obs_iff hM hle).mpr
      exact Or.inr ⟨ha, (common_iff M (b-a)).mpr
        (fun d dp dl => dvd_gap hle (hd d dp dl))⟩
    apply (probe_exact hM n r).mpr
    by_cases hnr : n≤r
    · exact ordered n r hnr (by omega) hc
    · exact fun f x => (ordered r n (by omega) hr (fun d dp dl => (hc d dp dl).symm) f x).symm

/-- Total semantic map, even on inputs not equal to a Church numeral.
    The fallback is irrelevant on representable inputs. -/
def finiteLookup {M : Nat} (hM : 0 < M) (u : Numeral (Fin M)) : Nat :=
  ((List.range (bound M)).find? (probe hM u)).getD 0

def finiteDivider {M : Nat} (hM : 0 < M) (g : Nat) (u : Numeral (Fin M)) : Numeral Bool :=
  numeral (finiteLookup hM u / g)

theorem finiteDivider_correct {M g : Nat} (hM : 0 < M) (hr : Respects M g) (n : Nat) :
    Pointwise (finiteDivider hM g (numeral n)) (numeral (n/g)) := by
  have ⟨r,hrange,hprobe⟩ := bounded_numeral_probe hM n
  have hrange' : r ∈ List.range (bound M) := List.mem_range.mpr hrange
  unfold finiteDivider finiteLookup
  cases hf : (List.range (bound M)).find? (probe hM (numeral n)) with
  | none => exact False.elim ((List.find?_eq_none.mp hf) r hrange' hprobe)
  | some i =>
    change ObsBool (i/g) (n/g)
    have E := (probe_exact hM n i).mp (List.find?_some hf)
    by_cases hi : i≤n
    · exact hr i n hi (fun f x => (E f x).symm)
    · exact fun f x => (hr n i (by omega) E f x).symm

theorem implements_iff {M g : Nat} (hM : 0 < M) (hg : 0 < g) :
    Implementer M g ↔ g≤M-1 ∧ (2*g)∣clockLCM M := by
  rw [← fixed_division_criterion hM hg]
  constructor
  · rintro ⟨H,hrespect,hcorrect⟩ n m _ h
    intro f x
    exact ((hcorrect n f x).symm.trans (hrespect (numeral n) (numeral m) h f x)).trans
      (hcorrect m f x)
  · intro H
    refine ⟨finiteDivider hM g, ?_, finiteDivider_correct hM H⟩
    intro u v huv
    have e : u=v := funext fun f => funext fun x => huv f x
    subst v
    exact fun _ _ => rfl

#print axioms probe_exact
#print axioms finiteDivider_correct
#print axioms implements_iff
end FiniteProofActions.Division

namespace FiniteProofActions.Division
open FiniteProofActions

private theorem period_mono {M N : Nat} (h : M≤N) :
    clockLCM M ∣ clockLCM N := by
  apply (common_iff M (clockLCM N)).mpr
  intro d hd hdl
  exact (common_iff N (clockLCM N)).mp (Nat.dvd_refl _) d hd (Nat.le_trans hdl h)

private theorem work_upward {M N g : Nat} (h : M≤N) :
    (g≤M-1 ∧ (2*g)∣clockLCM M) → (g≤N-1 ∧ (2*g)∣clockLCM N) :=
  fun k => ⟨by omega, Nat.dvd_trans k.2 (period_mono h)⟩

theorem empty_impossible (g : Nat) (hg : 0 < g) :
    ¬ Implementer 0 g := by
  rintro ⟨H,h,correct⟩
  have x : Pointwise (numeral (A:=Fin 0) 0) (numeral g) := fun _ x => Fin.elim0 x
  have E := ((correct 0 Bool.not false).symm.trans
    (h (numeral 0) (numeral g) x Bool.not false)).trans (correct g Bool.not false)
  have z : 0/g=0 := Nat.zero_div _
  have o : g/g=1 := Nat.div_self hg
  rw [z,o] at E
  cases E

theorem sharp_boundary {M g T : Nat} (hg : 0 < g) (hT : 0 < T)
    (pass : g≤T-1 ∧ 2*g∣clockLCM T)
    (fail : ¬ (g≤(T-1)-1 ∧ 2*g∣clockLCM (T-1))) :
    Implementer M g ↔ T ≤ M := by
  by_cases hM : 0 < M
  · rw [implements_iff hM hg]
    constructor
    · intro h
      by_cases hh : T≤M
      · exact hh
      · exact False.elim (fail (work_upward (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hh)) h))
    · intro h
      exact work_upward h pass
  · have E : M=0 := Nat.eq_zero_of_not_pos hM
    subst M
    exact ⟨fun h => False.elim (empty_impossible g hg h),
      fun ht => False.elim ((Nat.not_le_of_lt hT) ht)⟩

theorem halves_need_four (M : Nat) : Implementer M 2 ↔ 4≤M :=
  sharp_boundary (by decide) (by decide) (by decide) (by decide)

theorem thirds_need_four (M : Nat) : Implementer M 3 ↔ 4≤M :=
  sharp_boundary (by decide) (by decide) (by decide) (by decide)

theorem quarters_need_eight (M : Nat) : Implementer M 4 ↔ 8≤M :=
  sharp_boundary (by decide) (by decide) (by decide) (by decide)

theorem eighths_need_sixteen (M : Nat) : Implementer M 8 ↔ 16≤M :=
  sharp_boundary (by decide) (by decide) (by decide) (by decide)

#print axioms sharp_boundary
#print axioms halves_need_four
#print axioms thirds_need_four
#print axioms quarters_need_eight
#print axioms eighths_need_sixteen
end FiniteProofActions.Division
