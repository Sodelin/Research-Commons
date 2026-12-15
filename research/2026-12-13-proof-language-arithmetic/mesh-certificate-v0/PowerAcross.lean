import PowerMemo
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo
variable {n m : Nat}

def Fits (v : Weight m) (w : Weight n) (a : Nat) (ha : a ≤ m) (b : Nat) : Prop :=
  ∃ f : Fin a → Fin n, StrictRow f ∧ (∀ i,(f i).val < b) ∧
    ∀ i,v ⟨i.val,Nat.lt_of_lt_of_le i.isLt ha⟩ ≤ w (f i)

def greedy (v : Weight m) (w : Weight n) :
    (b : Nat) → b ≤ n → (a : Nat) → a ≤ m → Bool
  | _,_,0,_ => true
  | 0,_,_+1,_ => false
  | b+1,h,a+1,l =>
    if v ⟨a,l⟩ ≤ w ⟨b,h⟩ then greedy v w b (Nat.le_of_lt h) a (Nat.le_of_lt l)
    else greedy v w b (Nat.le_of_lt h) (a+1) l

theorem greedy_ok (v : Weight m) (w : Weight n) (b : Nat) (h : b≤n) (a : Nat) (l : a≤m) :
    greedy v w b h a l=true ↔ Fits v w a l b := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact ⟨fun _=>⟨(fun i=>nomatch i),(fun i=>nomatch i),(fun i=>nomatch i),
      (fun i=>nomatch i)⟩,fun _=>rfl⟩
    | succ a =>
      constructor
      · intro g; contradiction
      rintro ⟨_,_,bound,_⟩
      exact False.elim (Nat.not_lt_zero _ (bound ⟨a,Nat.lt_succ_self _⟩))
  | succ b ih =>
    cases a with
    | zero => exact ⟨fun _=>⟨(fun i=>nomatch i),(fun i=>nomatch i),(fun i=>nomatch i),
      (fun i=>nomatch i)⟩,fun _=>rfl⟩
    | succ a =>
      rw [greedy]
      split
      next fits =>
        apply (ih ..).trans
        constructor
        · rintro ⟨f,ord,bound,ok⟩
          let g (i : Fin (a+1)) : Fin n := if l : i.val<a then f ⟨i.val,l⟩ else ⟨b,h⟩
          refine ⟨g,?_,?_,?_⟩
          · intro i j e
            unfold g
            rw [dif_pos (Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ j.isLt))]
            split
            · exact ord _ _ e
            exact bound _
          · intro i
            unfold g
            split
            · exact Nat.lt_succ_of_lt (bound _)
            exact Nat.lt_succ_self _
          intro i
          unfold g
          split
          next u => exact ok ⟨i.val,u⟩
          next u =>
            have E : i = ⟨a,Nat.lt_succ_self _⟩ := Fin.ext
              (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt u))
            cases E;exact fits
        rintro ⟨f,ord,bound,ok⟩
        let g (i : Fin a) : Fin (a+1) := ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
        refine ⟨fun i=>f (g i),fun i j e=>ord _ _ e,?_,fun i=>ok (g i)⟩
        intro i
        let last : Fin (a+1) := ⟨a,Nat.lt_succ_self _⟩
        exact Nat.lt_of_lt_of_le (ord (g i) last i.isLt) (Nat.le_of_lt_succ (bound last))
      next miss =>
        apply (ih ..).trans
        constructor
        · rintro ⟨f,ord,bound,ok⟩
          exact ⟨f,ord,fun i=>Nat.lt_succ_of_lt (bound i),ok⟩
        rintro ⟨f,ord,bound,ok⟩
        refine ⟨f,ord,?_,ok⟩
        let last : Fin (a+1) := ⟨a,Nat.lt_succ_self _⟩
        have lt : (f last).val < b := by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (bound last)) with e|p
          · have t := ok last
            rw [show f last=⟨b,h⟩ from Fin.ext e] at t
            exact False.elim (miss t)
          exact p
        intro i
        exact Nat.lt_of_le_of_lt ((compares f ord i last).mp (Nat.le_of_lt_succ i.isLt)) lt

#print axioms greedy_ok

def matchesRow (v : Weight m) (w : Weight n) :=
  if greedy v w n (Nat.le_refl _) m (Nat.le_refl _) then true
  else greedy v (flipRow w) n (Nat.le_refl _) m (Nat.le_refl _)

theorem matches_ok (v : Weight m) (w : Weight n) (c : matchesRow v w=true) {a b : Nat}
    (ab : a ≤ b) (s : testCuts a w=true) : testCuts b v=true := by
  unfold matchesRow at c
  split at c
  next h =>
    obtain ⟨f,ord,_,l⟩ := (greedy_ok ..).mp h
    exact subrow_win f ord l ab s
  obtain ⟨f,ord,_,l⟩ := (greedy_ok ..).mp c
  exact subrow_win f ord l ab ((reverse_ok ..).mp s)

#print axioms matches_ok

namespace Across
def lookup (k : Nat) (v : Weight m) (e : Entry n) : Option Bool :=
  if e.answer then
    if e.limit ≤ k then if matchesRow v e.credit then some true else none else none
  else
    if k ≤ e.limit then if matchesRow e.credit v then some false else none else none

theorem lookup_ok (k) (v : Weight m) (e : Entry n) (b : Bool)
    (hit : lookup k v e=some b) : b=true ↔ testCuts k v=true := by
  unfold lookup at hit
  split at hit
  next y =>
    split at hit
    next g =>
      split at hit
      next c =>
        cases hit
        exact ⟨fun _=>matches_ok _ _ c g (e.valid.mp y),fun _=>rfl⟩
      contradiction
    contradiction
  next no =>
    split at hit
    next g =>
      split at hit
      next c =>
        cases hit
        exact ⟨(fun h=>nomatch h),fun h=>False.elim (no (e.valid.mpr (matches_ok _ _ c g h)))⟩
      contradiction
    contradiction

#print axioms lookup_ok


def find (k : Nat) (v : Weight n) : List (Sigma Entry) → Option Bool
  | [] => none
  | ⟨_,e⟩ :: es =>
    match lookup k v e with
    | none => find k v es
    | some b => some b

theorem find_ok (k : Nat) (v : Weight n) (es : List (Sigma Entry)) (b : Bool)
    (hit : find k v es=some b) : b=true ↔ testCuts k v=true := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨m,e⟩ := e
    rw [find] at hit
    cases g : lookup k v e with
    | none => rw [g] at hit; exact ih hit
    | some x => rw [g] at hit; cases hit;exact lookup_ok _ _ _ _ g

#print axioms find_ok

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


#print axioms memo_physical


def tripleBank : Bank := { entries := [⟨3,saveRow 2 (fun _=>1)⟩] }

theorem comparison :
    (Memo.solve 2 (fun _ : Fin 2=>1) tripleBank).bank.expanded=2 ∧
    (solve 2 (fun _ : Fin 2=>1) tripleBank).bank.expanded=0 ∧
    (solve 2 (fun _ : Fin 2=>1) tripleBank).bank.hits=1 := ⟨rfl,rfl,rfl⟩

#print axioms comparison
end Across
end FreeProofAction.PanelDesign.Adaptive.Memo
