import PanelAdaptive
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
open SuffixPanel (flag passes)
open SuffixSharp (Ready)
open SuffixCount (count)
open RadixPhase (Letter)
open PowerPanel (SameWord same zeros)
variable {Q : Type} {n : Nat}

-- Largest charge over root-to-leaf paths. Different queries can
-- attain their largest charges on different paths.
def peak (charge : Q → Nat) : Tree Q n → Nat
 | .leaf _ => 0
 | .ask q l r => max (peak charge l) (peak charge r) + charge q

theorem forced (read : Q → Fin n → Bool) (charge : Q → Nat)
    (a b : Fin n) (ne : a≠b)
    (cost : ∀ q, read q a ≠ read q b → 0 < charge q)
    (tree : Tree Q n) (w : Weight n) (win : Wins read tree w)
    (pa : 0 < w a) (pb : 0 < w b) :
    w a + w b ≤ peak charge tree + 1 := by
  induction tree generalizing w with
  | leaf x =>
    change ∀ i, 0 < w i → i=x at win
    exact False.elim (ne ((win a pa).trans (win b pb).symm))
  | ask q l r il ir =>
    let u := max (peak charge l) (peak charge r)
    have step (c : Bool) (x : 0 < after w (read q) c a) (y : 0 < after w (read q) c b) :
        after w (read q) c a + after w (read q) c b ≤ u+1 := by
      cases c with
      | false => exact Nat.le_trans (il _ win.1 x y) (Nat.succ_le_succ (both ..).1)
      | true => exact Nat.le_trans (ir _ win.2 x y) (Nat.succ_le_succ (both ..).2)
    change w a + w b ≤ u+charge q+1
    have honest (i) : after w (read q) (read q i) i=w i := if_pos rfl
    by_cases e : read q a=read q b
    · have eq : after w (read q) (read q a) b=w b := if_pos e.symm
      have h := step (read q a) (by rw [honest];exact pa) (by rw [eq];exact pb)
      rw [honest,eq] at h
      exact Nat.le_trans h (Nat.succ_le_succ (Nat.le_add_right _ _))
    have big := Nat.succ_le_succ (Nat.add_le_add_left (cost q e) u)
    apply Nat.le_trans _ big
    have pred (i : Fin n) (h : 1 < w i) : 0 < w i-1 ∧ w i-1+1=w i := by
      cases g : w i with
      | zero => rw [g] at h;exact False.elim (Nat.not_lt_zero _ h)
      | succ m => rw [g] at h;exact ⟨Nat.lt_of_succ_lt_succ h,rfl⟩
    by_cases x : 1 < w a
    · have eq : after w (read q) (read q b) a=w a-1 := if_neg e
      have h := step (read q b) (by rw [eq];exact (pred a x).1) (by rw [honest];exact pb)
      rw [eq,honest] at h
      have k := Nat.succ_le_succ h
      rw [←Nat.succ_add,show (w a-1).succ=w a from (pred a x).2] at k
      exact k
    by_cases y : 1 < w b
    · have eq : after w (read q) (read q a) b=w b-1 := if_neg (Ne.symm e)
      have h := step (read q a) (by rw [honest];exact pa) (by rw [eq];exact (pred b y).1)
      rw [honest,eq] at h
      have k := Nat.succ_le_succ h
      rw [←Nat.add_succ,show (w b-1).succ=w b from (pred b y).2] at k
      exact k
    exact Nat.add_le_add (Nat.le_trans (Nat.le_of_not_gt x) (Nat.succ_le_succ (Nat.zero_le _)))
      (Nat.le_of_not_gt y)

variable {r d : Body} {j : Nat}
def uses (w : List (Letter r)) (q : List (Letter r)) := if SameWord q w=true then 1 else 0

theorem required (s : Ready r d j) (power : Body.app d = VisibleSuffix.width r n)
    (t : Nat) (tree : Tree (List (Letter r)) (count r d 0 j))
    (win : Wins (flag s) tree (fun _=>t+1)) (m : Nat) (l : m<n) :
    t+(t+1) ≤ peak (uses (zeros r m)) tree := by
  obtain ⟨a,b,ha,hb,agree⟩ := PowerPanel.crucial s power m l
  have ne : a≠b := fun e=>hb (e ▸ ha)
  have cost (q) (e : flag s q a≠flag s q b) : 0 < uses (zeros r m) q := by
    unfold uses
    split
    · exact Nat.zero_lt_one
    next h =>
      have z := agree q (fun g=>h ((same ..).mpr g))
      apply False.elim
      apply e
      cases g : flag s q a with
      | true => exact ((passes ..).mpr (z.mp ((passes ..).mp g))).symm
      | false =>
        cases h : flag s q b with
        | false => rfl
        | true => exact False.elim (Bool.false_ne_true (g.symm.trans
            ((passes ..).mpr (z.mpr ((passes ..).mp h)))))
  have k := forced _ _ a b ne cost tree _ win (Nat.succ_pos _) (Nat.succ_pos _)
  change t+1+(t+1) ≤ _ at k
  rw [Nat.succ_add] at k
  exact Nat.le_of_succ_le_succ k

#print axioms forced
#print axioms required
end FreeProofAction.PanelDesign.Adaptive

