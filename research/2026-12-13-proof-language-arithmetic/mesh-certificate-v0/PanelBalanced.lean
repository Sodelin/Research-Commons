import PanelLower
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
namespace FreeProofAction.PanelDesign
open SuffixPanel (bits passes positive total skip candidate)
open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open RadixPhase (Letter)
open SuffixCount (count)
open PowerPanel (distance Apart tally)
variable {r d : Body} {n j k : Nat}
variable (s : Ready r d j) (f : Fin k → Label r d j)

def singles (i : Fin k) := candidate s (f i) (K d+i.val)

theorem single_hit (i : Fin k) :
    (singles s f i).length=K d+i.val ∧ SuffixWitness.Accept s (f i) (singles s f i) := by
  let x := SuffixDecode.decode r d j (f i)
  obtain ⟨y,z⟩ := SuffixWitness.narrow r d x (K d+i.val)
  obtain ⟨h,b⟩ := SuffixWitness.digits_ok (prefix_trans_body ⟨y,congrArg Body.app z⟩
    (SuffixStop.late (SuffixMachine.valid r d) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))))
  exact ⟨h,(reads ..).mpr (SuffixWitness.hit (x:=x) (d:=d) _ h b)⟩

theorem fresh_singles : Distinct (singles s f) := by
  intro i u e
  have t := ((single_hit s f i).1.symm.trans (congrArg List.length e)).trans (single_hit s f u).1
  apply Fin.ext
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun h=>Nat.ne_of_lt (Nat.add_lt_add_left h _) t.symm))
    (Nat.le_of_not_gt (fun h=>Nat.ne_of_lt (Nat.add_lt_add_left h _) t))

def assign {N : Nat} (z : Fin N) (u v : Nat) :
    (n : Nat) → (Fin n → Fin N) → Fin (u+v*n) → Fin N
  | 0,_ => fun _=>z
  | n+1,g => fun i=>if l : i.val<u+v*n then
      assign z u v n (fun a=>g ⟨a.val,Nat.lt_succ_of_lt a.isLt⟩) ⟨i.val,l⟩
    else g ⟨n,Nat.lt_succ_self _⟩

def frequency {N : Nat} (g : Fin k → Fin N) (b : Fin N) := tally (fun i=>decide (g i=b))

theorem repeated {N : Nat} (z : Fin N) (u v n : Nat) (g : Fin (n+1) → Fin N) (b : Fin N) :
    frequency (assign z u v (n+1) g) b=
    frequency (assign z u v n (fun a=>g ⟨a.val,Nat.lt_succ_of_lt a.isLt⟩)) b+
    if g ⟨n,Nat.lt_succ_self _⟩=b then v else 0 := by
  let f (i) := decide (assign z u v (n+1) g i=b)
  let w (i) := decide (assign z u v n (fun a=>g ⟨a.val,Nat.lt_succ_of_lt a.isLt⟩) i=b)
  have q (m) (l : m≤u+v*n) (t : m≤u+v*(n+1)) : total f m t=total w m l := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [total,total,ih _ _]
      have e : f ⟨m,t⟩=w ⟨m,l⟩ := by
        unfold f
        rw [assign]; dsimp only; rw [dif_pos (show m<u+v*n from l)]
      rw [e]
  have p (m) (l : u+v*n+m≤u+v*(n+1)) :
      total f (u+v*n+m) l=tally w+if g ⟨n,Nat.lt_succ_self _⟩=b then m else 0 := by
    induction m with
    | zero =>
      change total f (u+v*n) l=_
      rw [q _ (Nat.le_refl _)]
      split <;> rfl
    | succ m ih =>
      have e : f ⟨u+v*n+m,l⟩=decide (g ⟨n,Nat.lt_succ_self _⟩=b) := by
        unfold f
        rw [assign]; dsimp only; rw [dif_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _))]
      change total f ((u+v*n+m)+1) l=_
      rw [total,ih _,e]
      split
      · next h => rw [if_pos (of_decide_eq_true h),if_pos (of_decide_eq_true h),Nat.add_assoc]
      · next h =>
        have n : ¬g ⟨n,Nat.lt_succ_self _⟩=b := fun e=>h (decide_eq_true e)
        rw [if_neg n,if_neg n]
  have e : u+v*n+v=u+v*(n+1) := (Nat.add_assoc ..)
  have t := p v
  rw [e] at t
  exact t (Nat.le_refl _)

theorem assigned {N : Nat} (z : Fin N) (u v n : Nat) (g : Fin n → Fin N) :
    u≤frequency (assign z u v n g) z ∧
    ∀ i,v≤frequency (assign z u v n g) (g i) := by
  induction n with
  | zero =>
    have t (m) (l : m≤u) :
        total (fun _ : Fin u=>decide (z=z)) m l=m := by
      induction m with
      | zero => rfl
      | succ m ih => rw [total,if_pos (decide_eq_true rfl),ih _]
    exact ⟨Nat.le_of_eq (t _ (Nat.le_refl _)).symm,(fun i=>nomatch i)⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i=>g ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩)
    constructor
    · rw [repeated]
      exact Nat.le_trans a (Nat.le_add_right _ _)
    intro i
    rw [repeated]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with e|e
    · rw [if_pos (congrArg g (Fin.ext e.symm))]
      exact Nat.le_add_left _ _
    exact Nat.le_trans (b ⟨i.val,e⟩) (Nat.le_add_right _ _)

#print axioms single_hit
#print axioms fresh_singles
#print axioms repeated
#print axioms assigned

variable (cp : RadixReader.Coprime r d)
include cp in
theorem mass (a : Label r d j) :
    tally (bits s (singles s f) a)=frequency f a := by
  apply SuffixPanel.tally_eq _ _ _ _
  intro i _
  apply SuffixPanel.sameBool
  apply Iff.trans (positive ..)
  constructor
  · intro h
    exact decide_eq_true (SuffixPanel.singleton s cp _ _ _ (single_hit s f i).2 h)
  intro h
  have e : f i=a := of_decide_eq_true h
  exact e ▸ (single_hit s f i).2

def balanced (u v : Nat) := singles s (assign (SuffixPanel.last s) u v _ (skip (SuffixPanel.last s)))

include cp in
theorem balanced_ok (u v : Nat) (l : u≤v) :
    UniquePlan s (balanced s u v) (u+v) := by
  let z := SuffixPanel.last s
  let plan := assign z u v _ (skip z)
  have x := assigned z u v _ (skip z)
  have y (a : Label r d j) (e : a≠z) : v≤frequency plan a := by
    obtain ⟨i,h⟩ := SuffixPanel.present z a e
    exact h ▸ x.2 i
  have low (a : Label r d j) : u≤frequency plan a := by
    by_cases e : a=z
    · rw [e];exact x.1
    exact Nat.le_trans l (y _ e)
  refine ⟨fresh_singles s plan,?_⟩
  intro a b e
  unfold balanced
  rw [sum_distance _ _ (fun _ h g=>e (SuffixPanel.singleton s cp _ _ _
      ((positive ..).mp h) ((positive ..).mp g))),mass s _ cp,mass s _ cp]
  by_cases t : b=z
  · rw [Nat.add_comm u v]
    exact Nat.add_le_add (y _ (fun z'=>e (z'.trans t.symm))) (low b)
  exact Nat.add_le_add (low a) (y b t)

include cp in
theorem balanced_cost (nontrivial : 1<count r d 0 j) (u v : Nat) (l : u≤v) (g : v≤u+1) :
    distinctWidth s (u+v)=some (u+v*(count r d 0 j-1)) :=
  (feasible ..).mpr ⟨⟨_,balanced_ok s cp u v l⟩,fun _ p h=>coprime_lower s p cp nontrivial u v g h.2⟩

include cp in
theorem balanced_repeat_cost (nontrivial : 1<count r d 0 j) (u v : Nat) (l : u≤v) (g : v≤u+1) :
    (optimal s (u+v)).size=u+v*(count r d 0 j-1) :=
  Nat.le_antisymm ((least s _).2.2 _ _ (balanced_ok s cp u v l).2)
    (coprime_lower s _ cp nontrivial u v g (optimal s _).valid)

theorem trivial_cost (small : count r d 0 j≤1) (h : Nat) :
    distinctWidth s h=some 0 :=
  (feasible ..).mpr ⟨⟨(fun i=>nomatch i),(fun i=>nomatch i),fun a b e=>False.elim (e (Fin.ext
      ((Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le a.isLt small))).trans
        (Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le b.isLt small))).symm)))⟩,
        fun _ _ _=>Nat.zero_le _⟩

#print axioms mass
#print axioms balanced_ok
#print axioms balanced_cost
#print axioms balanced_repeat_cost
#print axioms trivial_cost
end FreeProofAction.PanelDesign
