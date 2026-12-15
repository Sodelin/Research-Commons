import PowerAcross
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Slack
variable {n m : Nat}

theorem overdraw (v : Weight m) (w : Weight n) (b) (h : b≤n) (a) (l : a≤m)
    (short : b<a) : greedy v w b h a l=false := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero _ short)
    | succ a => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero _ short)
    | succ a =>
      rw [greedy]
      split
      · exact ih _ _ _ (Nat.lt_of_succ_lt_succ short)
      exact ih _ _ _ (Nat.lt_trans (Nat.lt_succ_self _) short)

/-- A failed comparison while slack is zero has no legal continuation.
    The second field counts credit comparisons, not runtime. -/
def walk (v : Weight m) (w : Weight n) :
    (b : Nat) → b ≤ n → (a : Nat) → a ≤ m → Bool × Nat
  | _,_,0,_ => (true,0)
  | 0,_,_+1,_ => (false,0)
  | b+1,h,a+1,l =>
    let z := if v ⟨a,l⟩ ≤ w ⟨b,h⟩ then walk v w b (Nat.le_of_lt h) a (Nat.le_of_lt l)
      else if b<a+1 then (false,0) else walk v w b (Nat.le_of_lt h) (a+1) l
    (z.1,z.2+1)

def cost (v : Weight m) (w : Weight n) :
    (b : Nat) → b ≤ n → (a : Nat) → a ≤ m → Nat
  | _,_,0,_ => 0
  | 0,_,_+1,_ => 0
  | b+1,h,a+1,l =>
    (if v ⟨a,l⟩ ≤ w ⟨b,h⟩ then cost v w b (Nat.le_of_lt h) a (Nat.le_of_lt l)
      else cost v w b (Nat.le_of_lt h) (a+1) l) + 1

theorem walk_ok (v : Weight m) (w : Weight n) (b) (h : b≤n) (a) (l : a≤m) :
    (walk v w b h a l).1=greedy v w b h a l ∧ (walk v w b h a l).2 ≤ cost v w b h a l := by
  induction b generalizing a with
  | zero => cases a <;> exact ⟨rfl,Nat.le_refl _⟩
  | succ b ih =>
    cases a with
    | zero => exact ⟨rfl,Nat.le_refl _⟩
    | succ a =>
      rw [walk,cost,greedy]
      by_cases c : v ⟨a,l⟩ ≤ w ⟨b,h⟩
      · rw [if_pos c,if_pos c,if_pos c]
        have t := ih (Nat.le_of_lt h) a (Nat.le_of_lt l)
        exact ⟨t.1,Nat.succ_le_succ t.2⟩
      rw [if_neg c,if_neg c,if_neg c]
      by_cases s : b<a+1
      · rw [if_pos s,overdraw _ _ _ _ _ _ s]
        exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
      rw [if_neg s]
      have t := ih (Nat.le_of_lt h) (a+1) l
      exact ⟨t.1,Nat.succ_le_succ t.2⟩
#print axioms walk_ok

def matchFast (v : Weight m) (w : Weight n) : Bool :=
  if n<m then false else
    if (walk v w n (Nat.le_refl _) m (Nat.le_refl _)).1 then true
    else (walk v (flipRow w) n (Nat.le_refl _) m (Nat.le_refl _)).1

theorem match_exact (v : Weight m) (w : Weight n) :
    matchFast v w = matchesRow v w := by
  unfold matchFast matchesRow
  split
  next h =>
    rw [overdraw v w _ _ _ _ h,overdraw v (flipRow w) _ _ _ _ h];rfl
  rw [(walk_ok ..).1,(walk_ok ..).1]

theorem fail_cost (v : Weight m) (w : Weight n) (c : ∀ i j, ¬v i≤w j)
    (a : Nat) (l : a+1≤m) (b : Nat) (h : b≤n) :
    cost v w b h (a+1) l=b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [cost,if_neg (c _ _),ih]

theorem tight_failure (v w : Weight (n+1)) (c : ∀ i j, ¬v i≤w j) :
    walk v w (n+1) (Nat.le_refl _) (n+1) (Nat.le_refl _)=(false,1) ∧
    cost v w (n+1) (Nat.le_refl _) (n+1) (Nat.le_refl _)=n+1 := by
  refine ⟨?_,fail_cost _ _ c _ _ _ _⟩
  rw [walk,if_neg (c _ _),if_pos (Nat.lt_succ_self _)]
#print axioms tight_failure
#print axioms match_exact

def lookup (k : Nat) (v : Weight m) (e : Entry n) : Option Bool :=
  if e.answer then
    if e.limit ≤ k then if matchFast v e.credit then some true else none else none
  else
    if k ≤ e.limit then if matchFast e.credit v then some false else none else none

def find (k : Nat) (v : Weight n) : List (Sigma Entry) → Option Bool
  | [] => none
  | ⟨_,e⟩ :: es =>
    match lookup k v e with
    | none => find k v es
    | some b => some b


theorem find_exact (k) (v : Weight n) (es : List (Sigma Entry)) :
    find k v es = Across.find k v es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨m,e⟩ := x
    rw [find,Across.find,ih]
    unfold lookup Across.lookup
    rw [match_exact,match_exact]
    cases h : Across.lookup k v e <;> unfold Across.lookup at h <;> rw [h] <;> rfl
#print axioms find_exact

def reuse (k : Nat) (v : Weight n) (s : Bank) (compute : Bank → Run (fastCuts k v=true)) :
    Run (fastCuts k v=true) :=
  let c := compact v
  have link : fastCuts k v=true ↔ testCuts k c=true := (fastCuts_ok k v).trans (compact_ok v k)
  match g : find k c s.entries with
  | some b => ⟨b,{ s with hits := s.hits+1 },(Across.find_ok k c s.entries b ((find_exact k c s.entries).symm.trans g)).trans link.symm⟩
  | none =>
    let x := compute { s with expanded := s.expanded+1 }
    let e : Entry (support v).size := ⟨c,k,x.out,x.valid.trans link⟩
    ⟨x.out,{ x.bank with entries := ⟨_,e⟩ :: x.bank.entries },x.valid⟩

def solve : (k : Nat) → {n : Nat} → (w : Weight n) → Bank → Run (fastCuts k w=true)
  | 0,_,w,s => reuse 0 w s (fun b=>literal (decide (vol 0 w ≤ 1)) b)
  | k+1,_,w,s => reuse (k+1) w s (fun b=>by
    rw [fastCuts]
    let v := compact w
    by_cases h : vol (k+1) v ≤ cap (k+1)+1
    · rw [if_pos h]
      refine castRun (orRun (literal (decide (vol 0 v ≤ 1)) b)
        (properRun (f:=fun i=>fastCuts k (after v (cut (i+1)) false)=true ∧
          fastCuts k (after v (cut (i+1)) true)=true) (fun i x=>
            andRun (solve k (after v (cut (i+1)) false) x)
              (fun y=>solve k (after v (cut (i+1)) true) y)) (support w).size)) ?_
      apply Iff.trans _ or_eq
      constructor
      · rintro (a|⟨i,l,g⟩)
        · exact Or.inl a
        exact Or.inr ((proper_ok ..).mpr ⟨i,l,and_truth.mpr g⟩)
      rintro (a|h')
      · exact Or.inl a
      obtain ⟨i,l,g⟩ := (proper_ok ..).mp h'
      exact Or.inr ⟨i,l,and_truth.mp g⟩
    rw [if_neg h]; exact literal false b)

#print axioms solve
#print axioms reuse

def report (k : Nat) (w : Weight n) : Bool × Nat × Nat :=
  let x := solve k w {}
  (x.out,x.bank.expanded,x.bank.hits)





open SuffixPanel (flag)
open SuffixSharp (Ready)
open SuffixCount (count)
open VisibleSuffix (width)
theorem memo_physical {r d : Body} {j : Nat}
    (s : Ready r d j) (power : Body.app d=width r n) (w : Weight (count r d 0 j)) (k)
    (bank : Bank) :
    (solve k (fun i : Fin (n+1)=>w (ladder r d j i)) bank).out=true ↔ Solves (flag s) w k :=
  (solve _ _ _).valid.trans (compact_physical s power w k)


#print axioms memo_physical



def supply : Weight 5 := fun i=>if i.val<3 then 2 else 1
theorem probe :
    walk (fun _ : Fin 4=>2) supply 5 (Nat.le_refl _) 4 (Nat.le_refl _)=(false,2) ∧
    cost (fun _ : Fin 4=>2) supply 5 (Nat.le_refl _) 4 (Nat.le_refl _)=5 ∧
    matchFast (fun _ : Fin 4=>2) supply=false := ⟨rfl,rfl,rfl⟩
#print axioms probe
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Slack
