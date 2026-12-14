import PowerMedian
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
open SuffixPanel (flag passes seek)
open SuffixSharp (Ready)
open SuffixCount (count)
open SuffixRelabel (Label reads)
open RadixPhase (Letter)
open PowerPanel (zeros hit)
open VisibleSuffix (width)
variable {n k m : Nat} {Q : Type} (read : Q → Fin n → Bool)

-- Restrict a winning tree to an injectively enumerated subfamily.
theorem restrict_solve (row : Fin (m+1) → Fin n)
    (inj : ∀ a b, row a=row b → a=b) (w : Weight n) (tree : Tree Q n)
    (win : Wins read tree w) :
    Solves (fun q i=>read q (row i)) (fun i=>w (row i)) (depth tree) := by
  induction tree generalizing w with
  | leaf x =>
    change ∀ i,0<w i → i=x at win
    cases seek (fun i=>0<w (row i)) (fun _=>inferInstance) with
    | mk o h =>
      cases o with
      | none => exact ⟨.leaf ⟨0,Nat.succ_pos _⟩,Nat.zero_le _,fun i p=>False.elim (h i i.isLt p)⟩
      | some a => exact ⟨.leaf a,Nat.zero_le _,fun i p=>inj i a ((win _ p).trans (win _ h.1).symm)⟩
  | ask q l r il ir =>
    obtain ⟨u,hu,pu⟩ := il _ win.1
    obtain ⟨v,hv,pv⟩ := ir _ win.2
    refine ⟨.ask q u v,Nat.succ_le_succ ?_,pu,pv⟩
    change (if depth u ≤ depth v then depth v else depth u) ≤ max (depth l) (depth r)
    split
    · exact Nat.le_trans hv (both ..).2
    exact Nat.le_trans hu (both ..).1

def center (c : Fin n) : Weight n := fun i=>if i=c then 2 else 1

theorem center_vol (c : Fin n) (w : Weight n) (shape : ∀ i,w i=center c i)
    (k : Nat) : vol k w=n+k := by
  have e (m) (l : m≤n) :
      stock (fun i=>sphere k (w i)) m l=m+(if c.val<m then k else 0) := by
    induction m with
    | zero => rw [if_neg (Nat.not_lt_zero _)];rfl
    | succ m ih =>
      rw [stock,ih,shape,center]
      by_cases h : c.val=m
      · rw [if_pos (show (⟨m,l⟩ : Fin n)=c from Fin.ext h.symm),sphere_two,h,
          if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _),Nat.succ_add];rfl
      rw [if_neg (show (⟨m,l⟩ : Fin n)≠c from fun x=>h (congrArg Fin.val x.symm)),sphere_one]
      by_cases z : c.val<m
      · rw [if_pos z,if_pos (Nat.lt_succ_of_lt z),Nat.succ_add]
      rw [if_neg z,if_neg (show ¬c.val<m+1 from fun x=>z (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x) h))]
  unfold vol total
  rw [e,if_pos c.isLt]

theorem flank_bound (c : Fin n) (row : Fin (m+1) → Fin n)
    (inj : ∀ a b, row a=row b → a=b) (pivot : Fin (m+1)) (p : row pivot=c)
    (q : Q) (side : ∀ i, read q (row i)=read q c)
    (tree : Tree Q n) (h : depth tree≤k)
    (win : Wins read tree (after (center c) (read q) (read q c))) :
    m+1+k ≤ cap k+1 := by
  obtain ⟨u,g,z⟩ := restrict_solve read row inj _ tree win
  have b := sphere_bound _ u _ z k (Nat.le_trans g h)
  have shape (i) : after (center c) (read q) (read q c) (row i)=center pivot i := by
    rw [after,if_pos (side i),center,center]
    by_cases e : i=pivot
    · rw [e,p,if_pos rfl,if_pos rfl]
    rw [if_neg e,if_neg (fun f=>e (inj _ _ (f.trans p.symm)))]
  exact Nat.le_trans (Nat.le_of_eq (center_vol pivot _ shape k).symm) b

variable {r d : Body} {j : Nat}
def level (r d : Body) (j i : Nat) := SuffixCache.classify r d 0 j (width r i)

theorem adj (s : Ready r d j) (power : Body.app d=width r n) (i : Nat) (l : i<n) :
    level r d j i ≠ level r d j (i+1) ∧
    ∀ q, flag s q (level r d j i)=true → flag s q (level r d j (i+1))=true := by
  have split (a b : Nat) (h : a≤b) : ∃ m,b=a+m := by
    induction h with
    | refl => exact ⟨0,rfl⟩
    | step _ ih =>
      obtain ⟨u,e⟩ := ih
      exact ⟨u+1,congrArg Nat.succ e⟩
  obtain ⟨m,e⟩ := split (i+1) n l
  rw [e] at power
  have link (u q) : flag s q (level r d j u)=true ↔ hit r (i+1+m) (width r u) q :=
    (passes ..).trans (PowerPanel.interpreted s power _ _)
  have z := PowerPanel.one_word r i m
  constructor
  · intro g
    have h := (link _ _).mpr z.1
    rw [←g] at h
    exact z.2.1 ((link ..).mp h)
  intro q h
  apply (link ..).mpr
  have a := (link ..).mp h
  exact (z.2.2 q (fun u=>z.2.1 (u ▸ a))).mpr a

theorem level_mono (s : Ready r d j) (power : Body.app d=width r n)
    (i u : Nat) (h : i≤u) (l : u≤n) (q : List (Letter r)) :
    flag s q (level r d j i)=true → flag s q (level r d j u)=true := by
  induction h with
  | refl => exact fun x=>x
  | @step u _ ih => exact fun x=>(adj s power u l).2 q (ih (Nat.le_of_lt l) x)

theorem level_lt (s : Ready r d j) (power : Body.app d=width r n)
    (i u : Nat) (h : i<u) (l : u≤n) : level r d j i ≠ level r d j u := by
  intro e
  apply (adj s power i (Nat.lt_of_lt_of_le h l)).1
  apply (PowerPanel.complete s power (fun t : Fin n=>zeros r t.val)).mpr
    (fun t g=>⟨⟨t,g⟩,rfl⟩)
  intro t
  constructor
  · intro a
    exact (passes ..).mp ((adj s power i (Nat.lt_of_lt_of_le h l)).2 _ ((passes ..).mpr a))
  intro a
  rw [e]
  exact (passes ..).mp (level_mono s power (i+1) u h l _ ((passes ..).mpr a))

#print axioms flank_bound
#print axioms adj
#print axioms level_lt

theorem level_inj (s : Ready r d j) (power : Body.app d=width r n)
    (i u : Nat) (h : i≤n) (l : u≤n) (e : level r d j i=level r d j u) : i=u :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun g=>level_lt s power _ _ g h e.symm))
    (Nat.le_of_not_gt (fun g=>level_lt s power _ _ g l e))

theorem threshold_lower (s : Ready r d j) (power : Body.app d=width r (m+m))
    (p : 0<m) (k) (win : Solves (flag s) (center (level r d j m)) (k+1)) :
    m+1+k ≤ cap k+1 := by
  let c := level r d j m
  have lo (i : Fin (m+1)) : i.val ≤ m+m :=
    Nat.le_trans (Nat.le_of_lt_succ i.isLt) (Nat.le_add_right _ _)
  have hi (i : Fin (m+1)) : m+i.val ≤ m+m := Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) _
  obtain ⟨tree,h,g⟩ := win
  cases tree with
  | leaf x =>
    change ∀ i, 0 < center c i → i=x at g
    have pos (i) : 0 < center c i := by unfold center;split <;> exact Nat.succ_pos _
    exact False.elim (level_lt s power 0 m p (Nat.le_add_right _ _)
      ((g _ (pos _)).trans (g _ (pos _)).symm))
  | ask q l rt =>
    have e := Nat.le_of_succ_le_succ h
    cases z : flag s q c with
    | false =>
      apply flank_bound (flag s) c (fun i : Fin (m+1)=>level _ _ _ i.val)
        (fun a b t=>Fin.ext (level_inj s power _ _ (lo a) (lo b) t))
        ⟨m,Nat.lt_succ_self _⟩ rfl q _ l (Nat.le_trans (both ..).1 e)
      · rw [z];exact g.1
      intro i
      rw [z]
      change flag s q (level r d j i.val)=false
      cases a : flag s q (level r d j i.val) with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (z.symm.trans
          (level_mono s power _ m (Nat.le_of_lt_succ i.isLt) (Nat.le_add_right _ _) q a)))
    | true =>
      apply flank_bound (flag s) c (fun i : Fin (m+1)=>level _ _ _ (m+i.val))
        (fun a b t=>Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (fun x=>Nat.ne_of_lt (Nat.add_lt_add_left x m) (level_inj s power _ _ (hi b) (hi a) t.symm))) (Nat.le_of_not_gt (fun x=>Nat.ne_of_lt (Nat.add_lt_add_left x m) (level_inj s power _ _ (hi a) (hi b) t)))))
        ⟨0,Nat.succ_pos _⟩ rfl q _ rt (Nat.le_trans (both ..).2 e)
      · rw [z];exact g.2
      intro i
      rw [z]
      exact level_mono s power m _ (Nat.le_add_right _ _) (hi i) q z
#print axioms threshold_lower

-- A genuine postreply state: ask the two adjacent all-zero words,
-- receive false then true. Every other label spends its single lie.
theorem reached (s : Ready r d j) (power : Body.app d=width r ((m+1)+(m+1)))
    (a : Label r d j) :
    after (after (fun _=>2) (flag s (zeros r m)) false)
      (flag s (zeros r (m+1))) true a=center (level r d j (m+1)) a := by
  let c := level r d j (m+1)
  have u := PowerPanel.one_word r (m+1) m
  have v := PowerPanel.one_word r m (m+1)
  have e : (m+1)+(m+1)=m+1+1+m := (Nat.succ_add (m+1) m).symm
  have h : flag s (zeros r (m+1)) c=true :=
    (passes ..).mpr ((PowerPanel.interpreted s power _ _).mpr v.1)
  have g : flag s (zeros r m) c=false := by
    cases t : flag s (zeros r m) c with
    | false => rfl
    | true =>
      rw [e] at power
      exact False.elim (u.2.1 ((PowerPanel.interpreted s power _ _).mp ((passes ..).mp t)))
  change _=center c a
  unfold after center
  by_cases z : a=c
  · rw [z,h,g,if_pos rfl,if_pos rfl,if_pos rfl]
  rw [if_neg z]
  cases x : flag s (zeros r m) a <;> cases y : flag s (zeros r (m+1)) a
  · rfl
  · exact False.elim (z (wall_jump s power (m+1) a c
      (fun t=>Bool.false_ne_true (x.symm.trans (t.trans y)))
      (fun t=>Bool.false_ne_true (g.symm.trans (t.trans h)))))
  · exact False.elim (Bool.false_ne_true (y.symm.trans (grows s power m (m+1) (Nat.le_succ _) a x)))
  rfl

theorem exact_counterstate (s : Ready r d j) (power : Body.app d=width r (m+m))
    (p : 0<m) (k) (hk : 2≤k) (eq : m+k=cap k+1) :
    let w := center (level r d j m)
    vol (k+1) w ≤ cap (k+1)+1 ∧
    ¬ Solves (flag s) w (k+1) ∧ Solves (flag s) w (k+2) := by
  have bill (u) : vol u (center (level r d j m))=m+m+1+u := by
    rw [center_vol _ _ (fun _=>rfl),PowerPanel.pure_count s power]
  have v : m+m+1+(k+1) ≤ cap (k+1)+1 := by
    rw [cap_step,←eq,Nat.add_add_add_comm m k m k,Nat.succ_add]
    exact Nat.add_le_add_left (Nat.add_le_add_left hk k) _
  refine ⟨?_,?_,?_⟩
  · rw [bill];exact v
  · intro win
    have t := threshold_lower s power p k win
    rw [Nat.succ_add,eq] at t
    exact Nat.not_succ_le_self _ t
  apply bisect (flag s) (SuffixPanel.last s) (zeros r) (m:=m+m+1)
    (last_true s power) (fun i _=>wall_jump s power i) _ _
    (fun _=>by unfold center;split;exact Nat.le_refl _;exact Nat.le_succ _)
  rw [bill]
  exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) v) _
#print axioms reached
#print axioms exact_counterstate
end FreeProofAction.PanelDesign.Adaptive

