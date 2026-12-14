import Init
import Init.Omega
set_option autoImplicit false
namespace Slit
abbrev Pt := Int × Int
abbrev Face := Pt × Pt × Pt
def N : Pt := (0,1)
def S : Pt := (0,-1)
def E : Pt := (1,0)
def W : Pt := (-1,0)
def lin (u v : Int) (a : Pt) := u*a.1+v*a.2
def Edge (a b : Pt) : Prop := ∃ u v, 0<lin u v a ∧ 0<lin u v b
def Safe (f : Face) : Prop := ∃ u v, 0<lin u v f.1 ∧ 0<lin u v f.2.1 ∧ 0<lin u v f.2.2

-- Half-open convention: axis endpoints belong to the upper sheet.
def anchor (a : Pt) := if 0≤a.2 then N else S
def horizontal (a b : Pt) := b.1*a.2-a.1*b.2
def rayX (a b : Pt) := if 0≤a.2 then horizontal a b else horizontal b a
def pivot (a b : Pt) := if 0<rayX a b then E else W
def hit (a b : Pt) : Int :=
  if 0≤a.2 then (if 0≤b.2 then 0 else if 0<horizontal a b then -1 else 0)
  else (if 0≤b.2 then (if 0<horizontal b a then 1 else 0) else 0)

def parts (a b : Pt) : List Face :=
  if anchor a = anchor b then [(a,b,anchor a)] else
  [(a,b,pivot a b),(a,pivot a b,anchor a),(pivot a b,b,anchor b)]

theorem intercept {a b : Pt} {u v : Int} (ha : 0<lin u v a) (hb : 0<lin u v b)
    (ya : 0≤a.2) (yb : b.2<0) : 0<u*horizontal a b := by
  have h := Int.add_pos_of_pos_of_nonneg (Int.mul_pos ha (show 0< -b.2 by omega))
    (Int.mul_nonneg (Int.le_of_lt hb) ya)
  simp only [lin,horizontal,Int.mul_neg,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,
    Int.mul_left_comm] at h ⊢
  omega

theorem pivot_inside {a b : Pt} {u v : Int} (ha : 0<lin u v a) (hb : 0<lin u v b)
    (m : anchor a ≠ anchor b) : 0<lin u v (pivot a b) := by
  have h : 0<u*rayX a b := by
    unfold anchor at m
    unfold rayX
    split
    next h => exact intercept ha hb h (by split at m <;> split at m <;> first | contradiction | omega)
    next h => exact intercept hb ha (by split at m <;> split at m <;> first | contradiction | omega) (by omega)
  unfold pivot
  split
  next g =>
    simp only [lin,E,Int.mul_one,Int.mul_zero,Int.add_zero]
    apply Int.lt_of_not_ge
    intro n
    have d := Int.mul_le_mul_of_nonneg_right n (Int.le_of_lt g)
    rw [Int.zero_mul] at d
    omega
  next g =>
    simp only [lin,W,Int.mul_neg,Int.mul_one,Int.mul_zero,Int.add_zero]
    apply Int.lt_of_not_ge
    intro n
    have d := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt g) (show 0≤u by omega)
    rw [Int.mul_zero] at d
    omega

theorem raise {a b : Pt} {u v : Int} (ha : 0<lin u v a) (hb : 0<lin u v b)
    (ya : 0≤a.2) (yb : 0≤b.2) : Safe (a,b,N) := by
  let w := if 0<v then v else 1
  have p : 0<w := by unfold w; split <;> omega
  have h : v≤w := by unfold w; split <;> omega
  have x := Int.mul_le_mul_of_nonneg_right h ya
  have y := Int.mul_le_mul_of_nonneg_right h yb
  refine ⟨u,w,?_,?_,?_⟩
  · change 0<lin u w a
    unfold lin at *; omega
  · change 0<lin u w b
    unfold lin at *; omega
  · simp only [lin,N,Int.mul_zero,Int.zero_add,Int.mul_one];exact p

theorem lower {a b : Pt} {u v : Int} (ha : 0<lin u v a) (hb : 0<lin u v b)
    (ya : a.2≤0) (yb : b.2≤0) : Safe (a,b,S) := by
  let w := if v<0 then v else -1
  have p : w<0 := by unfold w; split <;> omega
  have h : w≤v := by unfold w; split <;> omega
  have x := Int.mul_le_mul_of_nonneg_right h (show 0≤ -a.2 by omega)
  have y := Int.mul_le_mul_of_nonneg_right h (show 0≤ -b.2 by omega)
  simp only [Int.mul_neg] at x y
  refine ⟨u,w,?_,?_,?_⟩
  · change 0<lin u w a
    unfold lin at *; omega
  · change 0<lin u w b
    unfold lin at *; omega
  · simp only [lin,S,Int.mul_zero,Int.zero_add,Int.mul_neg,Int.mul_one];omega

theorem parts_safe {a b : Pt} (e : Edge a b) : ∀ f ∈ parts a b, Safe f := by
  obtain ⟨u,v,ha,hb⟩ := e
  have ns : N≠S := by decide
  have sn : S≠N := fun h => ns h.symm
  unfold parts
  split
  next h =>
    simp only [List.mem_singleton,forall_eq]
    unfold anchor at h ⊢
    split <;> split at h <;> try split at h
    all_goals first | contradiction | exact raise ha hb (by omega) (by omega) | exact lower ha hb (by omega) (by omega)
  next h =>
    have p := pivot_inside ha hb h
    have z : (pivot a b).2=0 := by unfold pivot;split <;> rfl
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨u,v,ha,hb,p⟩
    · unfold anchor
      split
      · exact raise ha p (by omega) (by omega)
      · exact lower ha p (by omega) (by omega)
    · unfold anchor
      split
      · exact raise p hb (by omega) (by omega)
      · exact lower p hb (by omega) (by omega)

abbrev Charge := Pt → Pt → Int
def Alt (q : Charge) := ∀ x y, q x y= -q y x
def face (q : Charge) (f : Face) := q f.1 f.2.1 + q f.2.1 f.2.2 + q f.2.2 f.1
def pay (q : Charge) : List Face → Int
  | [] => 0
  | a::l => face q a + pay q l
def period (q : Charge) := q N W + q W S + q S E + q E N
def potential (q : Charge) (a : Pt) :=
  if 0≤a.2 then q N a else q N W + q W S + q S a

theorem local_identity {q : Charge} (h : Alt q) (a b : Pt) :
    q a b = potential q b - potential q a + hit a b*period q + pay q (parts a b) := by
  have ns : N≠S := by decide
  have sn : S≠N := fun t => ns t.symm
  have v := h a N
  have j := h a S
  have w := h b N
  have t := h b S
  have ae := h a E
  have be := h b E
  have aw := h a W
  have bw := h b W
  have ne := h N E
  have se := h S E
  have nw := h N W
  have sw := h S W
  by_cases y : 0≤a.2 <;> by_cases z : 0≤b.2 <;>
    simp only [parts,potential,hit,period,anchor,pivot,rayX,y,z,ns,sn,if_true,if_false,
      eq_self,pay,face,Int.zero_mul] <;>
    try split
  all_goals try simp only [pay,face,Int.zero_mul,Int.mul_neg,Int.one_mul]
  all_goals omega

def path (q : Charge) (x : Nat → Pt) : Nat → Int
  | 0 => 0
  | n+1 => path q x n + q (x n) (x (n+1))
def ledger (x : Nat → Pt) : Nat → List Face
  | 0 => []
  | n+1 => parts (x n) (x (n+1)) ++ ledger x n

theorem pay_append (q : Charge) (l t : List Face) :
    pay q (l++t)=pay q l+pay q t := by
  induction l with
  | nil => simp [pay]
  | cons a l ih => simp only [List.cons_append,pay,ih]; omega

theorem identity {q : Charge} (h : Alt q) (x : Nat → Pt) (n : Nat) :
    path q x n = potential q (x n) - potential q (x 0) +
      path hit x n * period q + pay q (ledger x n) := by
  induction n with
  | zero => simp [path,ledger,pay]
  | succ n ih =>
    simp only [path,ledger,pay_append,Int.add_mul]
    rw [ih,local_identity h (x n) (x (n+1))]
    omega

theorem size (x : Nat → Pt) (n : Nat) : (ledger x n).length ≤ 3*n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [ledger,List.length_append]
    unfold parts
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem guards {x : Nat → Pt} {n : Nat} (h : ∀ i, i<n → Edge (x i) (x (i+1))) :
    ∀ f ∈ ledger x n, Safe f := by
  induction n with
  | zero => simp [ledger]
  | succ n ih =>
    intro f hf
    rw [ledger,List.mem_append] at hf
    exact hf.elim (parts_safe (h n (by omega)) f) (ih (fun i hi => h i (by omega)) f)

-- Finite chains, no simplicity, no nonrepetition and no analytic premise.
theorem split_loop {x : Nat → Pt} {n : Nat} (closed : x n=x 0)
    (guard : ∀ i, i<n → Edge (x i) (x (i+1))) :
    (ledger x n).length ≤ 3*n ∧ (∀ f ∈ ledger x n, Safe f) ∧
    ∀ q : Charge, Alt q →
    path q x n - path hit x n * period q = pay q (ledger x n) := by
  refine ⟨size x n,guards guard,?_⟩
  intro q h
  have i := identity h x n
  rw [closed] at i
  omega

theorem pay_bound (q : Charge) (l : List Face) (eps : Int)
    (small : ∀ f ∈ l, -eps≤face q f ∧ face q f≤eps) :
    -((l.length:Int)*eps)≤pay q l ∧ pay q l≤(l.length:Int)*eps := by
  induction l with
  | nil => simp [pay]
  | cons a l ih =>
    have h := ih (fun f hf => small f (List.mem_cons_of_mem a hf))
    have j := small a (List.mem_cons_self)
    simp only [pay,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    constructor <;> omega

theorem loop_bound {x : Nat → Pt} {n : Nat} (closed : x n=x 0)
    (guard : ∀ i, i<n → Edge (x i) (x (i+1)))
    {q : Charge} (hq : Alt q) {eps : Int} (he : 0≤eps)
    (small : ∀ f ∈ ledger x n, Safe f → -eps≤face q f ∧ face q f≤eps) :
    let gap := path q x n - path hit x n * period q;
    -(3*(n:Int)*eps)≤gap ∧ gap≤3*(n:Int)*eps := by
  obtain ⟨s,g,d⟩ := split_loop closed guard
  have b := pay_bound q _ eps (fun f hf => small f hf (g f hf))
  have t := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr s) he
  simp only [Int.natCast_mul] at t
  change _ ≤ 3*(n:Int)*eps at t
  dsimp only
  rw [d q hq]
  constructor <;> omega

theorem unit_hit : hit N W + hit W S + hit S E + hit E N = 1 := by decide

#print axioms split_loop
#print axioms loop_bound
#print axioms unit_hit
end Slit
