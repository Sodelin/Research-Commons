import PowerAffine
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine
variable {n : Nat}

/-- Solve over a prefix of unknown addresses, with the suffix already assigned.
A rejected subtree excludes every completion, not just the inspected assignments. -/
def Possible (ts : List (Claim n)) (k : Nat) (z : Row n) :=
  ∃ f,Fits ts f ∧ ∀ i : Fin n,k≤i.val → mask ts i=true → f i=z i

inductive Result (ts : List (Claim n)) (k : Nat) (z : Row n) where
  | yes (f : Row n) (ok : Fits ts f)
  | no (refute : ¬Possible ts k z)

def solve (ts : List (Claim n)) : (k : Nat) → k≤n → (z : Row n) → Result ts k z
  | 0,_,z =>
    if h : all ts z=true then .yes z ((all_ok ..).mp h)
    else .no (by
      rintro ⟨f,t,g⟩
      apply h
      rw [all_stable ts z f (fun i u=>(g i (Nat.zero_le _) u).symm)]
      exact (all_ok ..).mpr t)
  | k+1,l,z =>
    let i : Fin n := ⟨k,l⟩
    have step (f : Row n) (ok : Fits ts f)
        (agree : ∀ j : Fin n,k+1≤j.val → mask ts j=true → f j=z j)
        (b) (e : f i=b) : Possible ts k (put z i b) := by
      refine ⟨f,ok,?_⟩
      intro j h u
      unfold put
      split
      next r => rw [r,e]
      next r => exact agree j (Nat.lt_of_le_of_ne h (fun a=>r (Fin.ext a.symm))) u
    if active : mask ts i=true then
      match solve ts k (Nat.le_of_lt l) (put z i false) with
      | .yes f ok => .yes f ok
      | .no a =>
        match solve ts k (Nat.le_of_lt l) (put z i true) with
        | .yes f ok => .yes f ok
        | .no b => .no (by
          rintro ⟨f,t,g⟩
          cases e : f i
          · exact a (step f t g _ e)
          exact b (step f t g _ e))
    else
      match solve ts k (Nat.le_of_lt l) z with
      | .yes f ok => .yes f ok
      | .no a => .no (by
        rintro ⟨f,t,g⟩
        refine a ⟨f,t,?_⟩
        intro j h u
        exact g j (Nat.lt_of_le_of_ne h (fun e=>active ((congrArg (mask ts) (show i=j from Fin.ext e)).trans u))) u)

inductive Certificate (ts : List (Claim n)) where
  | witness (f : Row n) (ok : Fits ts f)
  | conflict (bad : ∀ f,¬Fits ts f)

def certify (ts : List (Claim n)) : Certificate ts :=
  match solve ts n (Nat.le_refl _) (fun _=>false) with
  | .yes f ok => .witness f ok
  | .no a => .conflict (fun f t=>a ⟨f,t,fun i h=>False.elim (Nat.not_lt_of_ge h i.isLt)⟩)

def compile (ts : List (Claim n)) : Policy n :=
  match certify ts with
  | .witness _ _ => gather (mask ts) (all ts) n (Nat.le_refl _) (fun _=>false)
  | .conflict _ => .stop false

theorem exact_price (ts : List (Claim n)) :
    SolvesRow (all ts) (compile ts) ∧
    (∀ p,SolvesRow (all ts) p → ∃ z,height (compile ts)≤(trace z p).length) ∧
    (∀ f g,trace f (compile ts)=trace g (compile ts)) ∧
    ((∃ f,Fits ts f) → height (compile ts)=countOn (mask ts)) ∧
    ((∀ f,¬Fits ts f) → height (compile ts)=0) := by
  unfold compile
  cases certify ts with
  | witness f ok =>
    obtain ⟨a,b⟩ := affine_price ts f ok
    exact ⟨b.1,fun p g=>⟨f,Nat.le_trans (Nat.le_of_eq b.2.1) (a p g).2.1⟩,
      fun x y=>(b.2.2 x).1.trans (b.2.2 y).1.symm,fun _=>b.2.1,fun bad=>False.elim (bad f ok)⟩
  | conflict bad =>
    exact ⟨(impossible ts bad).1,fun p _=>⟨fun _=>false,Nat.zero_le _⟩,fun _ _=>rfl,
      fun ⟨f,h⟩=>False.elim (bad f h),fun _=>rfl⟩
#print axioms solve
#print axioms certify
#print axioms exact_price

/-- Add equations with a common modulus. At modulus two this is row XOR. -/
def combine (a b : Claim n) : Claim n :=
  ⟨⟨a.row.d,a.row.pos,.merge a.row.x b.row.x,.merge a.row.y b.row.y⟩,
    a.left+b.left,a.right+b.right⟩

private theorem regroup (a b c d : Nat) : a+b+(c+d)=a+c+(b+d) := by
  rw [Nat.add_assoc a b,←Nat.add_assoc b,Nat.add_comm b c,Nat.add_assoc a c,Nat.add_assoc c]

theorem add_row (a b : Claim n) (d : a.row.d=b.row.d) (f : Row n) (pivot : Holds b f) :
    Holds (combine a b) f ↔ Holds a f := by
  unfold Holds at *
  unfold combine
  dsimp only [value]
  rw [regroup,regroup (value f a.row.y)]
  rw [←d] at pivot
  exact shift a.row.pos pivot _ _

theorem replace_row (a b : Claim n) (ts : List (Claim n)) (d : a.row.d=b.row.d) (f : Row n) :
    Fits (combine a b::b::ts) f ↔ Fits (a::b::ts) f := by
  constructor
  · intro h t m
    cases m with
    | head => exact (add_row a b d f (h b (.tail _ (.head _)))).mp (h _ (.head _))
    | tail _ g => exact h _ (.tail _ g)
  intro h t m
  cases m with
  | head => exact (add_row a b d f (h b (.tail _ (.head _)))).mpr (h _ (.head _))
  | tail _ g => exact h _ (.tail _ g)

inductive Derived (ts : List (Claim n)) : Claim n → Prop where
  | start {a} (mem : a∈ts) : Derived ts a
  | add {a b} (d : a.row.d=b.row.d) (x : Derived ts a) (y : Derived ts b) :
      Derived ts (combine a b)

theorem obstruction (ts : List (Claim n)) (r : Claim n) (derived : Derived ts r)
    (vanish : ∀ i,discord r.row.d r.row.x r.row.y i=false)
    (nonzero : answer r (fun _=>false)=false) : ∀ f,¬Fits ts f := by
  intro f ok
  have q : Holds r f := by
    clear vanish nonzero
    induction derived with
    | start h => exact ok _ h
    | add d _ _ a b => exact (add_row _ _ d f b).mpr a
  have g := all_stable [r] f (fun _=>false) (by
    intro i h
    have l := (mask_ok [r] i).mpr (by
      intro a t
      cases t with
      | head => exact vanish i
      | tail _ u => contradiction)
    rw [l] at h
    contradiction)
  change (answer r f && true)=(answer r (fun _=>false) && true) at g
  rw [nonzero,(answer_ok ..).mpr q] at g
  contradiction

#print axioms add_row
#print axioms replace_row
#print axioms obstruction

def pair (x y : Wiring n) (b : Nat) : Claim n := ⟨⟨2,by decide,x,y⟩,0,b⟩
def ab : Claim 3 := pair (.tap ⟨0,by decide⟩ 1) (.tap ⟨1,by decide⟩ 1) 0
def bc : Claim 3 := pair (.tap ⟨1,by decide⟩ 1) (.tap ⟨2,by decide⟩ 1) 0
def ac : Claim 3 := pair (.tap ⟨0,by decide⟩ 1) (.tap ⟨2,by decide⟩ 1) 1

theorem cycle_conflict : ∀ f,¬Fits [ab,bc,ac] f := by
  apply obstruction _ (combine (combine ab bc) ac)
    (.add rfl (.add rfl (.start (.head _)) (.start (.tail _ (.head _))))
      (.start (.tail _ (.tail _ (.head _)))))
  · intro i
    obtain ⟨k,h⟩ := i
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => exact False.elim (Nat.not_le_of_lt h (Nat.le_add_left 3 k))
  rfl
#print axioms cycle_conflict
#eval [[],[ab],[ab,bc],[ab,bc,ac]].map
  (fun ts=>(countOn (mask ts),height (compile ts)))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine
