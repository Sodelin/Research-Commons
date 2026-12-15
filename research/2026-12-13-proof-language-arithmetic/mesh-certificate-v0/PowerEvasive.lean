import PowerSlack
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across
variable {n m : Nat}
def bit (f : Fin n → Bool) : Weight n := fun i=>if f i then 1 else 0
def donor (f : Fin n → Bool) : Weight n := fun i=>if f i then 2 else 1
def countOn (f : Fin n → Bool) := total (bit f)

theorem quota (f : Fin n → Bool) (b) (h : b≤n) (a) (l : a≤m) :
    greedy (fun _=>2) (donor f) b h a l=true ↔ a≤stock (bit f) b h := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact ⟨fun _=>Nat.zero_le _,fun _=>rfl⟩
    | succ a => exact ⟨(fun h=>nomatch h),fun h=>False.elim (Nat.not_succ_le_zero _ h)⟩
  | succ b ih =>
    cases a with
    | zero => exact ⟨fun _=>Nat.zero_le _,fun _=>rfl⟩
    | succ a =>
      rw [greedy,stock]
      have splitBool : ∀ x : Bool, x=false ∨ x=true := by intro x;cases x;exact Or.inl rfl;exact Or.inr rfl
      rcases splitBool (f ⟨b,h⟩) with u|u
      · have e : donor f ⟨b,h⟩=1 := by unfold donor;rw [u];rfl
        have d : bit f ⟨b,h⟩=0 := by unfold bit;rw [u];rfl
        rw [e,d,if_neg (Nat.not_succ_le_self 1)];exact ih .. 
      have e : donor f ⟨b,h⟩=2 := by unfold donor;rw [u];rfl
      have d : bit f ⟨b,h⟩=1 := by unfold bit;rw [u];rfl
      rw [e,d,if_pos (Nat.le_refl _)]
      exact (ih ..).trans ⟨Nat.succ_le_succ,Nat.le_of_succ_le_succ⟩

theorem revStrict {i j : Fin n} (l : i.val<j.val) : j.rev.val<i.rev.val := by
  apply Nat.lt_of_not_ge
  intro g
  have h := reverse_order g
  rw [reverse_reverse,reverse_reverse] at h
  exact Nat.not_lt_of_ge h l

theorem uniform_iff (m) (f : Fin n → Bool) :
    matchesRow (fun _ : Fin m=>2) (donor f)=true ↔ m≤countOn f := by
  unfold matchesRow
  split
  next h => exact ⟨fun _=>(quota ..).mp h,fun _=>rfl⟩
  next h =>
    constructor
    · intro g
      obtain ⟨a,o,_,l⟩ := (greedy_ok ..).mp g
      apply (quota f n (Nat.le_refl _) m (Nat.le_refl _)).mp
      apply (greedy_ok ..).mpr
      exact ⟨fun i=>(a i.rev).rev,fun i j t=>revStrict (o _ _ (revStrict t)),
        fun i=>(a i.rev).rev.isLt,fun i=>l i.rev⟩
    exact fun t=>False.elim (h ((quota ..).mpr t))

#print axioms uniform_iff
inductive Policy (n : Nat) where
  | stop (b : Bool)
  | ask (i : Fin n) (no yes : Policy n)

def readRow (f : Fin n → Bool) : Policy n → Bool
  | .stop b => b
  | .ask i no yes => if f i then readRow f yes else readRow f no

def height : Policy n → Nat
  | .stop _ => 0
  | .ask _ no yes => max (height no) (height yes) + 1

def Below (f g : Fin n → Bool) := ∀ i, f i=true → g i=true
def put (f : Fin n → Bool) (i : Fin n) (b : Bool) := fun j=>if j=i then b else f j

theorem single (f g : Fin n → Bool) (i : Fin n) (same : ∀ j,j≠i → f j=g j) :
    countOn f ≤ countOn g + 1 := by
  apply loss
  · intro a
    unfold bit
    split <;> split <;> first | exact Nat.zero_le _ | exact Nat.succ_le_succ (Nat.zero_le _)
  have exc (a) (l : bit g a < bit f a) : a=i := by
    by_cases e : a=i
    · exact e
    unfold bit at l
    rw [same a e] at l
    exact False.elim (Nat.lt_irrefl _ l)
  exact fun a b h g=>(exc a h).trans (exc b g).symm

theorem count_congr (f g : Fin n → Bool) (e : ∀ i,f i=g i) : countOn f=countOn g := by
  have h (m) (l : m ≤ n) : stock (bit f) m l=stock (bit g) m l := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [stock,stock,ih]
      have c : bit f ⟨m,l⟩=bit g ⟨m,l⟩ := by unfold bit;rw [e]
      rw [c]
  exact h n _

theorem hard (p : Policy n) (lo hi : Fin n → Bool) (bound : Below lo hi)
    (a : countOn lo < m) (b : m ≤ countOn hi)
    (ok : ∀ f,Below lo f → Below f hi → (readRow f p=true ↔ m≤countOn f)) :
    countOn hi ≤ countOn lo + height p := by
  induction p generalizing lo hi with
  | stop t =>
    have s : t=true := (ok hi bound (fun _ h=>h)).mpr b
    exact False.elim (Nat.not_le_of_lt a ((ok lo (fun _ h=>h) bound).mp s))
  | ask i no yes il ir =>
    change countOn hi ≤ countOn lo + (max (height no) (height yes) + 1)
    by_cases gap : countOn hi ≤ countOn lo + 1
    · exact Nat.le_trans gap (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
    by_cases choose : lo i=true ∨ (hi i=true ∧ countOn lo+1<m)
    · let up := put lo i true
      have u : Below lo up := by intro j h;unfold up put;split; rfl; exact h
      have g : Below up hi := by
        intro j h; unfold up put at h
        split at h
        next e => cases e; exact choose.elim (bound _) And.left
        exact bound j h
      have t := single up lo i (fun j e=>if_neg e)
      have z : countOn up<m := by
        rcases choose with c|c
        · have e : countOn up=countOn lo := by
            unfold up put
            exact count_congr _ _ (by intro j;split <;> first | rfl | subst j;exact c.symm)
          rw [e];exact a
        exact Nat.lt_of_le_of_lt t c.2
      have q := ir up hi g z b (by
        intro f x y
        have v := ok f (fun j h=>x j (u j h)) y
        rw [readRow,if_pos (x i (if_pos rfl))] at v;exact v)
      apply Nat.le_trans q
      apply Nat.le_trans (Nat.add_le_add t (both _ _).2)
      rw [Nat.succ_add];exact Nat.le_refl _
    let down := put hi i false
    have d : Below down hi := by intro j h;unfold down put at h;split at h;contradiction; exact h
    have g : Below lo down := by
      intro j h;unfold down put
      split
      next e => cases e; exact False.elim (choose (Or.inl h))
      exact bound j h
    have t := single hi down i (fun j e=>(show down j=hi j from if_neg e).symm)
    have z : m≤countOn down := by
      by_cases v : hi i=true
      · have r := Nat.le_of_not_gt (fun h=>choose (Or.inr ⟨v,h⟩))
        exact Nat.le_trans r (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.lt_of_not_ge gap) t))
      have e : countOn down=countOn hi := by
        unfold down put
        exact count_congr _ _ (by intro j;split <;> first | rfl | subst j;exact (Bool.eq_false_iff.mpr v).symm)
      rw [e]; exact b
    have q := il lo down g a z (by
      intro f x y
      have v := ok f x (fun j h=>d j (y j h))
      have c : ¬f i=true := fun h=>Bool.false_ne_true ((show down i=false from if_pos rfl).symm.trans (y i h))
      rw [readRow,if_neg c] at v; exact v)
    exact Nat.le_trans t (Nat.succ_le_succ (Nat.le_trans q (Nat.add_le_add_left (both ..).1 _)))
#print axioms hard

/-- Queries reveal one donor value, with no aggregate metadata. -/
def Decides (m : Nat) (p : Policy n) := ∀ f, readRow f p=true ↔
  Slack.matchFast (fun _ : Fin m=>2) (donor f)=true

theorem minimum (pos : 0<m) (l : m≤n) (p : Policy n) (ok : Decides m p) :
    n ≤ height p := by
  have small (k) (e : k≤n) : stock (bit (fun _ : Fin n=>false)) k e=0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [stock,ih];rfl
  have large (k) (e : k≤n) : stock (bit (fun _ : Fin n=>true)) k e=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [stock,ih];rfl
  have x : countOn (fun _ : Fin n=>false)=0 := small n _
  have y : countOn (fun _ : Fin n=>true)=n := large n _
  have h := hard (m:=m) p (fun _=>false) (fun _=>true) (fun _ _=>rfl)
    (by rw [x];exact pos) (by rw [y];exact l)
    (fun f _ _ => (ok f).trans (by rw [Slack.match_exact];exact uniform_iff _ _))
  rw [x,y,Nat.zero_add] at h
  exact h

def poll (m : Nat) : (k : Nat) → k≤n → Nat → Policy n
  | 0,_,u => .stop (decide (m≤u))
  | k+1,h,u => .ask ⟨k,h⟩ (poll m k (Nat.le_of_lt h) u) (poll m k (Nat.le_of_lt h) (u+1))

theorem poll_ok (f : Fin n → Bool) (m k : Nat) (h : k≤n) (u) :
    height (poll m k h u)=k ∧
    (readRow f (poll m k h u)=true ↔ m≤u+stock (bit f) k h) := by
  induction k generalizing u with
  | zero => exact ⟨rfl,⟨of_decide_eq_true,decide_eq_true⟩⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (Nat.le_of_lt h) u
    obtain ⟨c,d⟩ := ih (Nat.le_of_lt h) (u+1)
    rw [poll,height,a,c,readRow,stock]
    constructor
    · change (if k≤k then k else k)+1=k+1
      rw [if_pos (Nat.le_refl _)]
    split
    next g =>
      have e : bit f ⟨k,h⟩=1 := if_pos g
      rw [e];rw [Nat.succ_add] at d;exact d
    next g =>
      have e : bit f ⟨k,h⟩=0 := if_neg g
      rw [e];exact b

theorem sharp (pos : 0<m) (l : m≤n) :
    (∀ p : Policy n,Decides m p → n≤height p) ∧
    ∃ p : Policy n, Decides m p ∧ height p=n := by
  refine ⟨minimum pos l,poll m n (Nat.le_refl _) 0,?_,(poll_ok (fun _=>true) _ _ _ _).1⟩
  intro f
  rw [Slack.match_exact]
  have q := (poll_ok f m n (Nat.le_refl _) 0).2
  rw [Nat.zero_add] at q
  exact q.trans (uniform_iff m f).symm
#print axioms sharp
end FreeProofAction.PanelDesign.Adaptive.Memo.Across
