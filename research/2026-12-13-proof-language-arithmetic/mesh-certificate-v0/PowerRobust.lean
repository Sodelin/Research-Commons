import PowerAdaptive
import PowerPeak
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
open SuffixPanel (flag passes seek)
open SuffixSharp (Ready)
open SuffixCount (count)
open SuffixRelabel (Label reads)
open RadixPhase (Letter)
open PowerPanel (zeros hit)
open VisibleSuffix (width)
variable {n k : Nat} {Q : Type} (read : Q → Fin n → Bool)

-- Unlike independent majorities, discordant answers are charged against
-- the original global lie budget. A short vote leaves time for later lies.
theorem transfer_vote (q : Q) (w : Weight n) (a b m : Nat)
    (budget : a+b ≤ m+1)
    (fa : ∀ x, read q x=false → w x ≤ a)
    (tb : ∀ x, read q x=true → w x ≤ b)
    (next : ∀ (v : Weight n), (∀ x, v x ≤ w x) →
      ∀ c, (∀ x, 0 < v x → read q x=c) →
        ∀ m, (∀ x, v x ≤ m+1) → Solves read v (k+m)) :
    Solves read w (k+m) := by
  induction m using Nat.strongRecOn generalizing a b w with
  | ind m ih =>
    have done (c) (h : ∀ x, 0 < w x → read q x=c) : Solves read w (k+m) := by
      apply next w (fun _=>Nat.le_refl _) c h
      intro x
      cases e : read q x with
      | false => exact Nat.le_trans (fa x e) (Nat.le_trans (Nat.le_add_right _ _) budget)
      | true => exact Nat.le_trans (tb x e) (Nat.le_trans (Nat.le_add_left _ _) budget)
    cases a with
    | zero =>
      apply done true
      intro x p
      cases h : read q x with
      | false => exact False.elim (Nat.not_lt_of_ge (fa x h) p)
      | true => rfl
    | succ a =>
      cases b with
      | zero =>
        apply done false
        intro x p
        cases h : read q x with
        | true => exact False.elim (Nat.not_lt_of_ge (tb x h) p)
        | false => rfl
      | succ b =>
        cases m with
        | zero =>
          exact False.elim (Nat.not_lt_of_ge (Nat.le_of_succ_le_succ budget)
            (Nat.lt_of_lt_of_le (Nat.succ_pos a) (Nat.le_add_right _ _)))
        | succ m =>
          have step (c) (x) : after w (read q) c x ≤ w x := by
            unfold after
            split
            · exact Nat.le_refl _
            exact Nat.sub_le _ _
          have cont (c) (v : Weight n) (h : ∀ x, v x ≤ after w (read q) c x) :=
            next v (fun x=>Nat.le_trans (h x) (step c x))
          have dec (z u : Nat) (h : z ≤ u+1) : z-1 ≤ u := by
            cases z with
            | zero => exact Nat.zero_le _
            | succ z => exact Nat.le_of_succ_le_succ h
          obtain ⟨l,lw,lg⟩ := ih m (Nat.lt_succ_self m) (after w (read q) false) (a+1) b
            (Nat.le_of_succ_le_succ budget) (fun x h=>Nat.le_trans (step _ x) (fa x h))
            (fun x h=>by unfold after;rw [h,if_neg (Ne.symm Bool.false_ne_true)];exact dec _ _ (tb x h))
            (cont false)
          rw [Nat.succ_add] at budget
          obtain ⟨r,rw,rg⟩ := ih m (Nat.lt_succ_self m) (after w (read q) true) a (b+1)
            (Nat.le_of_succ_le_succ budget)
            (fun x h=>by unfold after;rw [h,if_neg Bool.false_ne_true];exact dec _ _ (fa x h))
            (fun x h=>Nat.le_trans (step _ x) (tb x h)) (cont true)
          refine ⟨.ask q l r,Nat.succ_le_succ ?_,lg,rg⟩
          change (if depth l ≤ depth r then depth r else depth l) ≤ k+m
          split
          · exact rw
          exact lw


-- A tree valid on a source set only has to cover the live labels.
theorem lift_tree (t : Nat) (tree : Tree Q n)
    (p : Weight n) (win : Wins read tree p)
    (w : Weight n) (bound : ∀ x, w x ≤ t+1)
    (support : ∀ x, 0 < w x → 0 < p x)
    (u : Nat) (rem : ∀ x, w x ≤ u+1) :
    Solves read w ((t+1)*depth tree+u) := by
  induction tree generalizing p w u with
  | leaf a =>
    change ∀ x, 0 < p x → x=a at win
    exact ⟨.leaf a,Nat.zero_le _,fun x h=>win x (support x h)⟩
  | ask q l r il ir =>
    change Solves read w ((t+1)*(max (depth l) (depth r)+1)+u)
    rw [Nat.mul_succ,Nat.add_assoc]
    apply transfer_vote read q w (t+1) (u+1) (t+1+u)
      (Nat.le_refl _) (fun x _=>bound x) (fun x _=>rem x)
    intro v sub c side m mb
    have vb (x) := Nat.le_trans (sub x) (bound x)
    have ok (x) (h : 0 < v x) : 0 < after p (read q) c x := by
      unfold after
      rw [if_pos (side x h)]
      exact support x (Nat.lt_of_lt_of_le h (sub x))
    cases c with
    | false =>
      obtain ⟨tr,le,f⟩ := il _ win.1 v vb ok m mb
      exact ⟨tr,Nat.le_trans le (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (both (depth l) (depth r)).1) m),f⟩
    | true =>
      obtain ⟨tr,le,f⟩ := ir _ win.2 v vb ok m mb
      exact ⟨tr,Nat.le_trans le (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (both (depth l) (depth r)).2) m),f⟩

theorem robust (t : Nat) (source : Solves read (fun _=>1) k) :
    Solves read (fun _=>t+1) ((t+1)*k+t) := by
  obtain ⟨tree,h,g⟩ := source
  obtain ⟨tr,le,f⟩ := lift_tree read t tree _ g (fun _=>t+1) (fun _=>Nat.le_refl _)
    (fun _ _=>Nat.zero_lt_one) t (fun _=>Nat.le_refl _)
  exact ⟨tr,Nat.le_trans le (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) t),f⟩

variable {r d : Body} {j : Nat}
theorem adaptive_budget (s : Ready r d j) (power : Body.app d = width r n)
    (t k : Nat) (enough : n ≤ cap k) :
    Solves (flag s) (fun _=>t+1) ((t+1)*k+t) :=
  robust _ t ((exact_noiseless s power k).mpr enough)

#print axioms transfer_vote
#print axioms lift_tree
#print axioms robust
#print axioms adaptive_budget

theorem peak_const (tree : Tree Q n) : peak (fun _=>1) tree = depth tree := by
  induction tree with
  | leaf => rfl
  | ask q l r il ir => rw [peak,depth,il,ir]

-- On a chain, answering as the middle label consumes at most one
-- outer credit. Once one extreme disappears use the pair bound.
theorem triple (a b c : Fin n) (ab : a≠b) (cb : c≠b)
    (between : ∀ q, read q a=read q b ∨ read q c=read q b)
    (tree : Tree Q n) (w : Weight n) (win : Wins read tree w)
    (mid : 0 < w b) (outer : 0 < w a ∨ 0 < w c) :
    w a+w c+w b ≤ depth tree+1 := by
  induction tree generalizing w with
  | leaf x =>
    change ∀ i, 0 < w i → i=x at win
    rcases outer with g|g
    · exact False.elim (ab ((win a g).trans (win b mid).symm))
    exact False.elim (cb ((win c g).trans (win b mid).symm))
  | ask q l r il ir =>
    have pair (i) (ne : i≠b) (p : 0 < w i) : w i+w b ≤ depth (.ask q l r)+1 := by
      have h := forced read (fun _=>1) i b ne (fun _ _=>Nat.zero_lt_one)
        (.ask q l r) w win p mid
      rw [peak_const] at h
      exact h
    by_cases x : 0 < w a
    · by_cases y : 0 < w c
      · let v := after w (read q) (read q b)
        have keep (i) (h : read q i=read q b) : v i=w i := if_pos h
        have step (i) : w i ≤ v i+1 := by
          unfold v after
          split
          · exact Nat.le_succ _
          cases w i with
          | zero => exact Nat.zero_le _
          | succ m => exact Nat.le_refl _
        have active : 0 < v a ∨ 0 < v c := by
          rcases between q with h|h
          · exact .inl (Nat.lt_of_lt_of_eq x (keep a h).symm)
          exact .inr (Nat.lt_of_lt_of_eq y (keep c h).symm)
        have vb : 0 < v b := Nat.lt_of_lt_of_eq mid (keep b rfl).symm
        have h : v a+v c+v b ≤ max (depth l) (depth r)+1 := by
          cases e : read q b with
          | false =>
            have z : Wins read l v := by unfold v;rw [e];exact win.1
            exact Nat.le_trans (il v z vb active) (Nat.succ_le_succ (both ..).1)
          | true =>
            have z : Wins read r v := by unfold v;rw [e];exact win.2
            exact Nat.le_trans (ir v z vb active) (Nat.succ_le_succ (both ..).2)
        apply Nat.le_trans _ (Nat.succ_le_succ h)
        rw [keep b rfl,←Nat.succ_add]
        apply Nat.add_le_add_right
        rcases between q with g|g
        · rw [keep a g]
          exact Nat.add_le_add_left (step c) _
        rw [keep c g,←Nat.succ_add]
        exact Nat.add_le_add_right (step a) _
      rw [Nat.le_zero.mp (Nat.le_of_not_gt y)]
      exact pair a ab x
    rw [Nat.le_zero.mp (Nat.le_of_not_gt x),Nat.zero_add]
    exact pair c cb (outer.resolve_left x)

theorem triple_power (s : Ready r d j) (power : Body.app d = width r (n+2))
    (t k : Nat) (win : Solves (flag s) (fun _=>t+1) k) :
    (t+1)*2+t ≤ k := by
  let label (m) := SuffixCache.classify r d 0 j (width r m)
  have link (m q) : flag s q (label m)=true ↔ hit r (n+2) (width r m) q :=
    (passes ..).trans (PowerPanel.interpreted s power _ _)
  have x := PowerPanel.one_word r (n+1) 0
  have y := PowerPanel.one_word r n 1
  have ab : label (n+2)≠label (n+1) := by
    intro e
    have h := (link (n+2) _).mpr x.1
    rw [e] at h
    exact x.2.1 ((link ..).mp h)
  have bc : label (n+1)≠label n := by
    intro e
    have h := (link (n+1) _).mpr y.1
    rw [e] at h
    exact y.2.1 ((link ..).mp h)
  have cmp (i u q) (e : hit r (n+2) (width r i) q ↔ hit r (n+2) (width r u) q) :
      flag s q (label i)=flag s q (label u) := by
    have z := (link i q).trans (e.trans (link u q).symm)
    cases g : flag s q (label i) with
    | true => exact (z.mp g).symm
    | false =>
      cases h : flag s q (label u) with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (g.symm.trans (z.mpr h)))
  have between (q : List (Letter r)) :
      flag s q (label (n+2))=flag s q (label (n+1)) ∨
      flag s q (label n)=flag s q (label (n+1)) := by
    cases q with
    | nil => exact .inr ((cmp _ _ _ (y.2.2 [] (fun e=>nomatch e))).symm)
    | cons a v => exact .inl (cmp _ _ _ (x.2.2 (a::v) (fun e=>nomatch e)))
  obtain ⟨tree,h,g⟩ := win
  have v := triple (flag s) _ _ _ ab (Ne.symm bc) between tree _ g (Nat.succ_pos _) (.inl (Nat.succ_pos _))
  apply Nat.le_trans _ h
  apply Nat.le_of_succ_le_succ
  rw [Nat.mul_succ,Nat.mul_one]
  exact v

theorem exact_two (s : Ready r d j) (power : Body.app d = width r 2)
    (t k : Nat) : Solves (flag s) (fun _=>t+1) k ↔ (t+1)*2+t ≤ k := by
  constructor
  · exact triple_power (n:=0) s power t k
  intro h
  obtain ⟨tree,p,g⟩ := adaptive_budget s power t 2 (Nat.le_succ 2)
  exact ⟨tree,Nat.le_trans p h,g⟩

theorem exact_three (s : Ready r d j) (power : Body.app d = width r 3)
    (t k : Nat) : Solves (flag s) (fun _=>t+1) k ↔ (t+1)*2+t ≤ k := by
  constructor
  · exact triple_power (n:=1) s power t k
  intro h
  obtain ⟨tree,p,g⟩ := adaptive_budget s power t 2 (Nat.le_refl 3)
  exact ⟨tree,Nat.le_trans p h,g⟩

#print axioms exact_three
#print axioms triple
#print axioms triple_power
#print axioms exact_two
end FreeProofAction.PanelDesign.Adaptive

