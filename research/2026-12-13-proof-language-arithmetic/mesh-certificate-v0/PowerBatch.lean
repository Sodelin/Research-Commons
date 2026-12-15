import PowerEdge
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across
variable {n m : Nat}

def block : List (Fin n) → (List Bool → Policy n) → Policy n
  | [],k => k []
  | i::xs,k => .ask i (block xs (fun bs=>k (false::bs))) (block xs (fun bs=>k (true::bs)))

inductive Scheduled : List Nat → Nat → Policy n → Prop where
  | stop (ws h b) : Scheduled ws h (.stop b)
  | step (w ws h) (xs : List (Fin n)) (k : List Bool → Policy n)
      (short : xs.length≤w) (room : xs.length≤h)
      (rest : ∀ bs,Scheduled ws (h-xs.length) (k bs)) :
      Scheduled (w::ws) h (block xs k)

def capacity : List Nat → Nat
  | [] => 0
  | w::ws => w + capacity ws

theorem block_bound (xs : List (Fin n)) (k : List Bool → Policy n) (c : Nat)
    (s : ∀ bs,height (k bs)≤c) : height (block xs k) ≤ xs.length+c := by
  induction xs generalizing k with
  | nil => rw [List.length_nil,Nat.zero_add];exact s []
  | cons i xs ih =>
    rw [block,height,List.length_cons,Nat.succ_add]
    apply Nat.succ_le_succ
    change (if _ then _ else _) ≤ _
    split
    · exact ih _ (fun bs=>s (true::bs))
    exact ih _ (fun bs=>s (false::bs))

theorem scheduled_bound {ws : List Nat} {p : Policy n} {h : Nat} (g : Scheduled ws h p) :
    height p ≤ capacity ws ∧ height p≤h := by
  induction g with
  | stop => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | step w ws h xs k short room _ ih =>
    refine ⟨Nat.le_trans (block_bound xs k _ (fun b=>(ih b).1))
      (Nat.add_le_add short (Nat.le_refl _)),Nat.le_trans (block_bound xs k _ (fun b=>(ih b).2)) ?_⟩
    rw [Nat.add_comm,diff_plus room];exact Nat.le_refl _

def plan (lo hi : Fin n → Bool) : (k : Nat) → k≤n → List (Fin n)
  | 0,_ => []
  | k+1,l =>
    let t := plan lo hi k (Nat.le_of_lt l)
    if lo ⟨k,l⟩ then t else if hi ⟨k,l⟩ then ⟨k,l⟩ :: t else t

def tally : List Bool → Nat
  | [] => 0
  | b::bs => if b then tally bs + 1 else tally bs

theorem block_read (xs : List (Fin n)) (k : List Bool → Policy n) (f : Fin n → Bool) :
    readRow f (block xs k) = readRow f (k (xs.map f)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons i xs ih =>
    rw [block,readRow,List.map_cons]
    cases f i
    · exact ih (fun bs=>k (false::bs))
    exact ih (fun bs=>k (true::bs))

#print axioms scheduled_bound
#print axioms block_read

theorem pack (xs : List (Fin n)) (w c : Nat) (l : xs.length≤w+c) :
    ∃ a b,xs=a++b ∧ a.length≤w ∧ b.length≤c := by
  induction w generalizing xs with
  | zero => rw [Nat.zero_add] at l;exact ⟨[],xs,rfl,Nat.zero_le _,l⟩
  | succ w ih =>
    cases xs with
    | nil => exact ⟨[],[],rfl,Nat.zero_le _,Nat.zero_le _⟩
    | cons i xs =>
      rw [Nat.succ_add] at l
      obtain ⟨a,b,e,s,t⟩ := ih xs (Nat.le_of_succ_le_succ l)
      exact ⟨i::a,b,congrArg (List.cons i) e,Nat.succ_le_succ s,t⟩

theorem block_append (xs ys : List (Fin n)) (k : List Bool → Policy n) :
    block (xs++ys) k = block xs (fun bs=>block ys (fun cs=>k (bs++cs))) := by
  induction xs generalizing k with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append,block,block,ih,ih];rfl

theorem appended (xs ys : List (Fin n)) : (xs++ys).length=xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons i xs ih => rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

theorem pack_plan (xs : List (Fin n)) (ws : List Nat) (h : Nat)
    (space : xs.length≤capacity ws) (room : xs.length≤h) (k : List Bool → Bool) :
    Scheduled ws h (block xs (fun bs=>.stop (k bs))) := by
  induction ws generalizing xs h k with
  | nil =>
    cases xs with
    | nil => exact .stop _ _ _
    | cons i xs => exact False.elim (Nat.not_succ_le_zero _ space)
  | cons w ws ih =>
    obtain ⟨a,b,e,l,g⟩ := pack xs w (capacity ws) space
    rw [e,block_append]
    rw [e,appended] at room
    apply Scheduled.step _ _ _ _ _ l (Nat.le_trans (Nat.le_add_right ..) room)
    intro bs
    have t := Nat.sub_le_sub_right room a.length
    rw [Nat.add_comm a.length,minus_self] at t
    exact ih b _ g t (fun cs=>k (bs++cs))

#print axioms pack_plan


theorem plan_exact (lo hi f : Fin n → Bool) (x : Below lo f) (y : Below f hi)
    (k) (h : k≤n) :
    stock (bit lo) k h + (plan lo hi k h).length=stock (bit hi) k h ∧
    stock (bit lo) k h + tally ((plan lo hi k h).map f)=stock (bit f) k h := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (Nat.le_of_lt h)
    rw [stock,stock,stock,plan]
    let i : Fin n := ⟨k,h⟩
    split
    next l =>
      rw [show bit lo i=1 from if_pos l,show bit f i=1 from if_pos (x i l),
        show bit hi i=1 from if_pos (y i (x i l)),Nat.succ_add,a,Nat.succ_add,b]
      exact ⟨rfl,rfl⟩
    next l =>
      rw [show bit lo i=0 from if_neg l]
      split
      next t =>
        rw [show bit hi i=1 from if_pos t,List.length_cons,List.map_cons,tally]
        refine ⟨congrArg Nat.succ a,?_⟩
        split
        next g => rw [show bit f i=1 from if_pos g];exact congrArg Nat.succ b
        next g => rw [show bit f i=0 from if_neg g];exact b
      next t =>
        rw [show bit hi i=0 from if_neg t,show bit f i=0 from if_neg (fun g=>t (y i g))]
        exact ⟨a,b⟩
#print axioms plan_exact
#print axioms pack
#print axioms appended

theorem batch_price (m : Nat) (lo hi : Fin n → Bool) (bound : Below lo hi)
    (promise : (Fin n → Bool) → Prop)
    (keep : ∀ f,Below lo f → Below f hi → Edge m f → promise f)
    (ws : List Nat) (h : Nat) :
    (∃ p,Scheduled ws h p ∧ Rows m lo hi promise p) ↔
      price m lo hi ≤ capacity ws ∧ price m lo hi ≤ h := by
  constructor
  · rintro ⟨p,s,g⟩
    have low := (edge_price m lo hi bound promise keep).1 p g
    exact ⟨Nat.le_trans low (scheduled_bound s).1,Nat.le_trans low (scheduled_bound s).2⟩
  rintro ⟨space,room⟩
  by_cases g : countOn lo<m ∧ m≤countOn hi
  · let xs := plan lo hi n (Nat.le_refl _)
    let k (bs : List Bool) := decide (m≤countOn lo+tally bs)
    have e : countOn lo+xs.length=countOn hi :=
      (plan_exact _ _ lo (fun _ h=>h) bound n (Nat.le_refl _)).1
    have val : price m lo hi=xs.length := by
      have r : price m lo hi=countOn hi-countOn lo := if_pos g
      rw [r,← e,Nat.add_comm,minus_self]
    rw [val] at space room
    refine ⟨_,pack_plan xs ws h space room k,?_⟩
    intro f x y _
    rw [block_read,Slack.match_exact]
    apply Iff.trans _ (uniform_iff _ _).symm
    have t : countOn lo+tally (xs.map f)=countOn f := (plan_exact _ _ _ x y _ _).2
    rw [← t];exact ⟨of_decide_eq_true,decide_eq_true⟩
  refine ⟨_,.stop ws h (decide (m≤countOn lo)),?_⟩
  intro f x y _
  rw [Slack.match_exact]
  apply Iff.trans _ (uniform_iff _ _).symm
  exact ⟨fun t=>Nat.le_trans (of_decide_eq_true t) (count_mono x),fun t=>
    decide_eq_true (Nat.le_of_not_gt (fun l=>g ⟨l,Nat.le_trans t (count_mono y)⟩))⟩

#print axioms batch_price

def rounds (b : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => b :: rounds b r

theorem parallel (m : Nat) (lo hi : Fin n → Bool) (bound : Below lo hi)
    (promise : (Fin n → Bool) → Prop)
    (keep : ∀ f,Below lo f → Below f hi → Edge m f → promise f)
    (b r h : Nat) :
    (∃ p,Scheduled (rounds b r) h p ∧ Rows m lo hi promise p) ↔
      price m lo hi ≤ b*r ∧ price m lo hi ≤ h := by
  have eq : capacity (rounds b r)=b*r := by
    induction r with
    | zero => exact (Nat.mul_zero _).symm
    | succ r ih => rw [rounds,capacity,ih,Nat.mul_succ,Nat.add_comm]
  rw [← eq];exact batch_price _ _ _ bound _ keep _ _
#print axioms parallel
end FreeProofAction.PanelDesign.Adaptive.Memo.Across
