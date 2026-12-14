import PanelPrice
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
open SuffixPanel (flag passes)
open SuffixSharp (Ready)
open SuffixCount (count)
open RadixPhase (Letter)
variable {n k : Nat}
abbrev Weight (n : Nat) := Fin n → Nat

def stock (w : Weight n) : (m : Nat) → m ≤ n → Nat
 | 0,_ => 0
 | m+1,h => stock w m (Nat.le_of_lt h) + w ⟨m,h⟩

def total (w : Weight n) := stock w n (Nat.le_refl _)
def Thin (w : Weight n) := ∀ a b, 0 < w a → 0 < w b → a=b

-- A single exceptional coordinate, losing at most one credit.
theorem loss (w v : Weight n) (one : ∀ a, w a ≤ v a + 1)
    (uniq : ∀ a b, v a < w a → v b < w b → a=b) :
    total w ≤ total v + 1 := by
  have localBound (m : Nat) (h : m ≤ n) :
      stock w m h ≤ stock v m h + 1 ∧
      (stock v m h < stock w m h → ∃ a, a.val < m ∧ v a < w a) := by
    induction m with
    | zero => exact ⟨Nat.zero_le _,fun e=>False.elim (Nat.lt_irrefl _ e)⟩
    | succ m ih =>
      let a : Fin n := ⟨m,h⟩
      obtain ⟨l,t⟩ := ih (Nat.le_of_lt h)
      rw [stock,stock]
      by_cases e : v a < w a
      · have q : stock w m (Nat.le_of_lt h) ≤ stock v m (Nat.le_of_lt h) := by
          apply Nat.le_of_not_lt
          intro z
          obtain ⟨b,g,f⟩ := t z
          exact Nat.ne_of_lt g (congrArg Fin.val (uniq b a f e))
        exact ⟨Nat.le_trans (Nat.add_le_add q (one a))
          (Nat.le_of_eq (Nat.add_assoc ..).symm),fun _=>⟨a,Nat.lt_succ_self _,e⟩⟩
      have q := Nat.le_of_not_lt e
      refine ⟨Nat.le_trans (Nat.add_le_add l q) (Nat.le_of_eq ?_),?_⟩
      · exact Nat.succ_add _ _
      intro z
      obtain ⟨b,g,f⟩ := t (Nat.lt_of_not_ge (fun u=>Nat.not_lt_of_ge (Nat.add_le_add u q) z))
      exact ⟨b,Nat.lt_succ_of_lt g,f⟩
  exact (localBound n (Nat.le_refl _)).1

def after (w : Weight n) (q : Fin n → Bool) (b : Bool) : Weight n :=
  fun a=>if q a = b then w a else w a - 1

def Singleton (q : Fin n → Bool) := ∀ a b, q a=true → q b=true → a=b

-- Leaves must identify every feasible label. Branches are chosen by the
-- received bit. Credit zero means infeasible; positive credit is the
-- number of lies still available plus one.
inductive Tree (Q : Type) (n : Nat) where
 | leaf : Fin n → Tree Q n
 | ask : Q → Tree Q n → Tree Q n → Tree Q n

variable {Q : Type} (read : Q → Fin n → Bool)

def Wins : Tree Q n → Weight n → Prop
 | .leaf a,w => ∀ b, 0 < w b → b=a
 | .ask q l r,w => Wins l (after w (read q) false) ∧ Wins r (after w (read q) true)

def depth : Tree Q n → Nat
 | .leaf _ => 0
 | .ask _ l r => max (depth l) (depth r) + 1

theorem both (a b : Nat) : a ≤ max a b ∧ b ≤ max a b := by
  change a ≤ (if a ≤ b then b else a) ∧ b ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [if_pos h]; exact ⟨h,Nat.le_refl _⟩
  rw [if_neg h]; exact ⟨Nat.le_refl _,Nat.le_of_not_ge h⟩

theorem thin_of_excess (single : ∀ q, Singleton (read q)) (tree : Tree Q n)
    (w : Weight n) (win : Wins read tree w) (big : depth tree + 1 < total w) :
    Thin w := by
  induction tree generalizing w with
  | leaf a =>
    change ∀ b, 0 < w b → b=a at win
    exact fun b c x y=>(win b x).trans (win c y).symm
  | ask q l r il ir =>
    let v := after w (read q) false
    let u := after w (read q) true
    have miss (a) (h : read q a=false) : v a=w a ∧ u a=w a-1 :=
      ⟨if_pos h,if_neg (fun g=>Bool.false_ne_true (h.symm.trans g))⟩
    have hit (a) (h : read q a=true) : u a=w a ∧ v a=w a-1 :=
      ⟨if_pos h,if_neg (fun g=>Bool.false_ne_true (g.symm.trans h))⟩
    have step (b) (a) : w a ≤ after w (read q) b a + 1 := by
      unfold after
      split
      · exact Nat.le_succ _
      cases w a with
      | zero => exact Nat.zero_le _
      | succ m => exact Nat.le_refl _
    have lb (a) (e : v a < w a) : read q a=true := by
      cases h : read q a with
      | true => rfl
      | false => exact False.elim (Nat.ne_of_lt e (miss a h).1)
    have vl := loss w v (step false) (fun a b x y=>single q a b (lb a x) (lb b y))
    change max (depth l) (depth r) + 1 + 1 < total w at big
    have gt (z : Weight n) (e : total w ≤ total z + 1) :=
      Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le big e)
    have left : Thin v := il v win.1 (Nat.lt_of_le_of_lt
      (Nat.succ_le_succ ((both (depth l) (depth r)).1)) (gt v vl))
    have rb (a) (e : u a < w a) : 0 < v a := by
      cases h : read q a with
      | true => exact False.elim (Nat.ne_of_lt e (hit a h).1)
      | false => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_eq e (miss a h).1.symm)
    have ul := loss w u (step true) (fun a b x y=>left a b (rb a x) (rb b y))
    have right : Thin u := ir u win.2 (Nat.lt_of_le_of_lt
      (Nat.succ_le_succ ((both (depth l) (depth r)).2)) (gt u ul))
    have small (a b) (x : 0 < w a) (y : 0 < w b) (ha : read q a=true) (hb : read q b=false) :
        a=b := by
      have low (c) : v c ≤ 0 + 1 := by
        apply Nat.le_of_not_gt
        intro z
        have e : c=b := left c b (Nat.lt_trans Nat.zero_lt_one z)
          (Nat.lt_of_lt_of_eq y (miss b hb).1.symm)
        subst c
        rw [(miss b hb).1] at z
        have p : 0 < u b := by
          rw [(miss b hb).2]
          cases g : w b with
          | zero => rw [g] at z; exact False.elim (Nat.not_lt_zero _ z)
          | succ m => rw [g] at z; exact Nat.lt_of_succ_lt_succ z
        have t := right a b (Nat.lt_of_lt_of_eq x (hit a ha).1.symm) p
        exact Bool.false_ne_true (hb.symm.trans ((congrArg (read q) t.symm).trans ha))
      have zero (m) (h : m≤n) : stock (fun _ : Fin n=>0) m h=0 := by
        induction m with
        | zero => rfl
        | succ m ih => exact ih _
      have bound := loss v (fun _=>0) low left
      unfold total at bound
      rw [zero] at bound
      exact False.elim (Nat.not_lt_of_ge bound (Nat.lt_of_le_of_lt
        (Nat.succ_le_succ (Nat.zero_le _)) (gt v vl)))
    intro a b x y
    cases ha : read q a <;> cases hb : read q b
    · exact left a b (Nat.lt_of_lt_of_eq x (miss a ha).1.symm)
        (Nat.lt_of_lt_of_eq y (miss b hb).1.symm)
    · exact (small b a y x hb ha).symm
    · exact small a b x y ha hb
    exact single q a b ha hb

theorem lower (single : ∀ q, Singleton (read q)) (tree : Tree Q n)
    (t : Nat) (many : 1<n) (win : Wins read tree (fun _=>t+1)) :
    (t+1)*n ≤ depth tree + 1 := by
  have total_eq (m) (h : m≤n) : stock (fun _ : Fin n=>t+1) m h=(t+1)*m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [stock,ih,Nat.mul_succ]
  apply Nat.le_of_not_gt
  intro e
  rw [←total_eq n (Nat.le_refl _)] at e
  have thin := thin_of_excess read single tree _ win e
  have eq := thin ⟨0,Nat.lt_trans Nat.zero_lt_one many⟩ ⟨1,many⟩
    (Nat.succ_pos _) (Nat.succ_pos _)
  exact Nat.ne_of_lt Nat.zero_lt_one (congrArg Fin.val eq)

variable {r d : Body} {j : Nat}
theorem physical (s : Ready r d j) (cp : RadixReader.Coprime r d)
    (many : 1<count r d 0 j) (t : Nat)
    (tree : Tree (List (Letter r)) (count r d 0 j))
    (win : Wins (flag s) tree (fun _=>t+1)) :
    UniquePlan s (balanced s t (t+1)) (t+(t+1)) ∧
    t+(t+1)*(count r d 0 j-1) ≤ depth tree := by
  refine ⟨balanced_ok s cp t (t+1) (Nat.le_succ _),?_⟩
  have b := lower (flag s) (fun q a b x y=>SuffixPanel.singleton s cp q a b
    ((passes ..).mp x) ((passes ..).mp y)) tree t many win
  apply Nat.le_of_succ_le_succ
  apply Nat.le_trans _ b
  apply Nat.le_of_eq
  rw [←Nat.succ_add,Nat.add_comm (Nat.succ t),←Nat.mul_succ]
  apply congrArg (fun x=>(t+1)*x)
  cases z : count r d 0 j with
  | zero => rw [z] at many; exact False.elim (Nat.not_lt_zero _ many)
  | succ m => rfl

#print axioms both
#print axioms loss
#print axioms thin_of_excess
#print axioms lower
#print axioms physical
end FreeProofAction.PanelDesign.Adaptive

