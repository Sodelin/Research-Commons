import EdgeOverlay
set_option autoImplicit false
namespace EdgeOverlay.Tight
open GaussianCleared TriangleResidual

def need (D : Int) (p : G) : Nat :=
  D.natAbs / Nat.gcd D.natAbs (Nat.gcd p.1.natAbs p.2.natAbs)

theorem reduce (d a r : Nat) (hd : 0<d) :
    d / Nat.gcd d a ∣ r ↔ d ∣ r*a := by
  rw [← Nat.dvd_mul_gcd_iff_dvd_mul, Nat.mul_comm r]
  have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
  constructor
  · intro z
    have k := Nat.mul_dvd_mul_left (Nat.gcd d a) z
    rwa [e] at k
  · intro z
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left a hd)
    rwa [e]

theorem need_iff {D R : Int} {p : G} (hd : 0<D) :
    need D p ∣ R.natAbs ↔ D ∣ R*p.1 ∧ D ∣ R*p.2 := by
  unfold need
  rw [reduce _ _ _ (by omega), ← Nat.gcd_mul_left, Nat.dvd_gcd_iff,
    ← Int.natAbs_mul, ← Int.natAbs_mul, Int.natAbs_dvd_natAbs, Int.natAbs_dvd_natAbs]

theorem zero_need {D : Int} (hd : 0<D) : need D (0,0) = 1 := by
  apply Nat.dvd_antisymm _ (Nat.one_dvd _)
  change need D (0,0) ∣ (1:Int).natAbs
  rw [need_iff hd]; simp

def cost (z h : G) := need (normSq z) (mul h (conj z))
def issue (z h : G) (R : Int) : G :=
  let p := mul h (conj z)
  (R*p.1 / normSq z, R*p.2 / normSq z)

theorem clear_iff {R : Int} {z h u : G} (hz : 0<normSq z) :
    pay R z h u ↔ mul (normSq z,0) u = mul (R,0) (mul h (conj z)) := by
  constructor
  · intro p
    rw [comm _ u, ← inv_exact z, ← assoc, p, assoc]
  · intro p
    have e := congrArg (fun v => mul v z) p
    dsimp only at e
    rw [assoc, assoc (R,0), assoc h, comm (conj z), inv_exact, ← assoc (R,0), comm _ (normSq z,0)] at e
    apply Prod.ext
    · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hz)
      simpa only [mul,Int.zero_mul,Int.sub_zero] using congrArg Prod.fst e
    · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hz)
      simpa only [mul,Int.zero_mul,Int.add_zero] using congrArg Prod.snd e

theorem necessary {R : Int} {z h u : G} (hz : 0<normSq z) (p : pay R z h u) :
    cost z h ∣ R.natAbs := by
  rw [cost, need_iff hz]
  have e := (clear_iff hz).mp p
  exact ⟨⟨u.1, by simpa only [mul,Int.zero_mul,Int.sub_zero] using congrArg Prod.fst e.symm⟩,
         ⟨u.2, by simpa only [mul,Int.zero_mul,Int.add_zero] using congrArg Prod.snd e.symm⟩⟩

theorem sufficient {R : Int} {z h : G} (hz : 0<normSq z) (p : cost z h ∣ R.natAbs) :
    pay R z h (issue z h R) := by
  rw [cost,need_iff hz] at p
  rw [clear_iff hz]
  apply Prod.ext
  · simpa only [issue,mul,Int.zero_mul,Int.sub_zero] using Int.mul_ediv_cancel' p.1
  · simpa only [issue,mul,Int.zero_mul,Int.add_zero] using Int.mul_ediv_cancel' p.2

def ledgerMin (c : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (ledgerMin c n) (c n)

theorem lcm_iff {a b r : Nat} : Nat.lcm a b ∣ r ↔ a ∣ r ∧ b ∣ r :=
  ⟨fun e => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) e, Nat.dvd_trans (Nat.dvd_lcm_right _ _) e⟩,
    fun ⟨l,r⟩ => Nat.lcm_dvd l r⟩

theorem ledger_iff (c : Nat → Nat) (n r : Nat) :
    ledgerMin c n ∣ r ↔ ∀ i, i<n → c i ∣ r := by
  induction n with
  | zero => simp [ledgerMin]
  | succ n ih =>
    rw [ledgerMin,lcm_iff,ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases h : i=n
      · rwa [h]
      · exact a i (by omega)
    · exact fun p => ⟨fun i hi => p i (by omega), p n (by omega)⟩

variable {a h k : G}

def portAt (x : Mesh a h) (i : Nat) := atTag a h x.d (x.t i)
def moveAt (x : Mesh a h) (i : Nat) := step (x.x (i+1)-x.x i) h
def req (x : Mesh a h) (i : Nat) := cost (portAt x i) (moveAt x i)
def stockMin (x : Mesh a h) := ledgerMin (req x) x.n
def receipts (x : Mesh a h) (R : Int) (i : Nat) := issue (portAt x i) (moveAt x i) R

theorem admissible (x : Mesh a h) (R : Int) :
    stockMin x ∣ R.natAbs ↔ ∃ u, Cells x R u := by
  rw [stockMin,ledger_iff]
  constructor
  · exact fun p => ⟨receipts x R,fun i hi =>
      sufficient (Int.lt_of_lt_of_le (Int.mul_pos x.hd x.hd) (x.guard i hi)) (p i hi)⟩
  · exact fun ⟨u,p⟩ i hi => necessary (Int.lt_of_lt_of_le (Int.mul_pos x.hd x.hd) (x.guard i hi)) (p i hi)

theorem positive (x : Mesh a h) : stockMin x ≠ 0 := by
  have aux (n : Nat) (hn : n≤x.n) : ledgerMin (req x) n ≠ 0 := by
    induction n with
    | zero => simp [ledgerMin]
    | succ n ih =>
      apply Nat.lcm_ne_zero (ih (by omega))
      have hp : 0<normSq (portAt x n) := Int.lt_of_lt_of_le (Int.mul_pos x.hd x.hd) (x.guard n hn)
      exact Nat.ne_of_gt (Nat.div_gcd_pos_of_pos_left _ (show 0<(normSq (portAt x n)).natAbs by omega))
  exact aux x.n (Nat.le_refl _)

def triple (x : Mesh a h) (y : Mesh a k) (w : Mesh (add a h) (sub k h)) :=
  Nat.lcm (stockMin x) (Nat.lcm (stockMin y) (stockMin w))

theorem exact_triple (x : Mesh a h) (y : Mesh a k) (w : Mesh (add a h) (sub k h)) :
    0<triple x y w ∧ ∀ R : Int, triple x y w ∣ R.natAbs ↔
      (∃ u, Cells x R u) ∧ (∃ v, Cells y R v) ∧ (∃ j, Cells w R j) := by
  constructor
  · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (positive x) (Nat.lcm_ne_zero (positive y) (positive w)))
  · intro R
    rw [triple,lcm_iff,lcm_iff,admissible,admissible,admissible]

theorem zero_cell (x : Mesh a h) {i : Nat} (hi : i<x.n) (hw : x.x (i+1)=x.x i) : req x i = 1 := by
  have hq : mul (moveAt x i) (conj (portAt x i)) = (0,0) := by
    simp [moveAt,hw,step,twice,add,sc,mul]
  rw [req,cost,hq]
  exact zero_need (Int.lt_of_lt_of_le (Int.mul_pos x.hd x.hd) (x.guard i hi))

#print axioms zero_cell
#print axioms zero_need
#print axioms exact_triple
end EdgeOverlay.Tight
