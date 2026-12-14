import PowerMirror
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
namespace Memo
variable {n : Nat}

structure Bank where
  entries : List (Sigma Entry) := []
  hits : Nat := 0
  expanded : Nat := 0

structure Run (spec : Prop) where
  out : Bool
  bank : Bank
  valid : out=true ↔ spec

def literal (b : Bool) (s : Bank) : Run (b=true) := ⟨b,s,Iff.rfl⟩

def castRun {p q : Prop} (x : Run p) (e : p ↔ q) : Run q :=
  ⟨x.out,x.bank,x.valid.trans e⟩

def orRun {a b : Prop} (x : Run a) (y : Bank → Run b) : Run (a ∨ b) :=
  if h : x.out then ⟨true,x.bank,⟨fun _=>Or.inl (x.valid.mp h),fun _=>rfl⟩⟩
  else
    let z := y x.bank
    ⟨z.out,z.bank,⟨fun g=>Or.inr (z.valid.mp g),fun g=>
      g.elim (fun l=>False.elim (h (x.valid.mpr l))) z.valid.mpr⟩⟩

def andRun {a b : Prop} (x : Run a) (y : Bank → Run b) : Run (a ∧ b) :=
  if h : x.out then
    let z := y x.bank
    ⟨z.out,z.bank,⟨fun g=>⟨x.valid.mp h,z.valid.mp g⟩,fun g=>z.valid.mpr g.2⟩⟩
  else ⟨false,x.bank,⟨(fun l=>nomatch l),fun g=>False.elim (h (x.valid.mpr g.1))⟩⟩

theorem or_eq {a b : Bool} : (a=true ∨ b=true) ↔ (a || b)=true := by
  cases a
  · exact ⟨fun g=>g.elim (fun l=>nomatch l) id,Or.inr⟩
  exact ⟨fun _=>rfl,fun _=>Or.inl rfl⟩

def scanRun {f : Nat → Prop} (eval : ∀ i,Bank → Run (f i)) :
    (m : Nat) → Bank → Run (∃ i,i ≤ m ∧ f i)
  | 0,s => castRun (eval 0 s) ⟨fun h=>⟨0,Nat.le_refl _,h⟩,by
      rintro ⟨i,l,h⟩;rw [Nat.le_zero.mp l] at h;exact h⟩
  | m+1,s => castRun (orRun (eval (m+1) s) (scanRun eval m)) (by
      constructor
      · rintro (a|⟨i,l,h⟩)
        · exact ⟨m+1,Nat.le_refl _,a⟩
        exact ⟨i,Nat.le_succ_of_le l,h⟩
      rintro ⟨i,l,h⟩
      rcases Nat.eq_or_lt_of_le l with e|d
      · rw [e] at h;exact Or.inl h
      exact Or.inr ⟨i,Nat.le_of_lt_succ d,h⟩)

def properRun {f : Nat → Prop} (eval : ∀ i,Bank → Run (f i)) :
    (m : Nat) → Bank → Run (∃ i,i+1<m ∧ f i)
  | 0,s => ⟨false,s,⟨(fun h=>nomatch h),fun h=>h.elim (fun _ g=>False.elim (Nat.not_lt_zero _ g.1))⟩⟩
  | 1,s => ⟨false,s,⟨(fun h=>nomatch h),fun h=>h.elim (fun _ g=>False.elim
      (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ g.1)))⟩⟩
  | m+2,s => castRun (scanRun eval m s) (by
      constructor
      · rintro ⟨i,l,h⟩;exact ⟨i,Nat.succ_lt_succ (Nat.lt_succ_of_le l),h⟩
      rintro ⟨i,l,h⟩;exact ⟨i,Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ l),h⟩)

def find (k : Nat) (v : Weight n) : List (Sigma Entry) → Option Bool
  | [] => none
  | ⟨m,e⟩ :: es =>
    if h : m=n then
      match lookup k v (h ▸ e) with
      | none => find k v es
      | some b => some b
    else find k v es

theorem find_ok (k : Nat) (v : Weight n) (es : List (Sigma Entry)) (b : Bool)
    (hit : find k v es=some b) : b=true ↔ testCuts k v=true := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨m,e⟩ := e
    rw [find] at hit
    split at hit
    next h =>
      cases h
      cases g : lookup k v e with
      | none => rw [g] at hit; exact ih hit
      | some x => rw [g] at hit; cases hit;exact lookup_ok _ _ _ _ g
    exact ih hit

#print axioms find_ok
#print axioms orRun
#print axioms andRun

def reuse (k : Nat) (v : Weight n) (s : Bank) (compute : Bank → Run (fastCuts k v=true)) :
    Run (fastCuts k v=true) :=
  let c := compact v
  have link : fastCuts k v=true ↔ testCuts k c=true := (fastCuts_ok k v).trans (compact_ok v k)
  match g : find k c s.entries with
  | some b => ⟨b,{ s with hits := s.hits+1 },(find_ok _ _ _ _ g).trans link.symm⟩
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

#eval report 5 (fun _ : Fin 4=>2)
#eval report 3 (fun _ : Fin 2=>2)
#eval report 2 (fun _ : Fin 4=>1)

open SuffixPanel (flag)
open SuffixSharp (Ready)
open SuffixCount (count)
open VisibleSuffix (width)
theorem memo_physical {r d : Body} {j : Nat}
    (s : Ready r d j) (power : Body.app d=width r n) (w : Weight (count r d 0 j)) (k)
    (bank : Bank) :
    (solve k (fun i : Fin (n+1)=>w (ladder r d j i)) bank).out=true ↔ Solves (flag s) w k :=
  (solve _ _ _).valid.trans (compact_physical s power w k)

theorem two_probe : report 3 (fun _ : Fin 2=>2)=(true,5,2) := by rfl
theorem four_probe : report 2 (fun _ : Fin 4=>1)=(true,4,2) := by rfl
#print axioms two_probe
#print axioms four_probe
#print axioms memo_physical
end Memo
end FreeProofAction.PanelDesign.Adaptive
