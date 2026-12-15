import PowerSparse
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts : List (Claim n)} {α β : Type}

-- Structural list and XOR helpers from PowerRank, PowerUpdate and PowerSparse.
private def Distinct : List α → Prop
  | [] => True
  | a::xs => (a∉xs) ∧ Distinct xs

private theorem inject (f : α → β) (xs : List α) (d : Distinct xs)
    (h : ∀ x,x∈xs → ∀ y,y∈xs → f x=f y → x=y) : Distinct (xs.map f) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨?_,ih d.2 (fun a m b l=>h a (.tail _ m) b (.tail _ l))⟩
    intro e
    obtain ⟨y,u,v⟩ := (mapped ..).mp e
    exact d.1 ((h y (.tail _ u) x (.head _) v) ▸ u)

private theorem union (xs ys : List α) (d : Distinct xs) (e : Distinct ys)
    (h : ∀ a,a∈xs → a∉ys) : Distinct (xs++ys) := by
  induction xs with
  | nil => exact e
  | cons x xs ih =>
    exact ⟨fun g=>((cat ..).mp g).elim d.1 (h _ (.head _)),ih d.2 (fun a m=>h a (.tail _ m))⟩

private theorem cut (q : List α) (i : α) (e : i∈q) :
    ∃ r : List α,r.length+1=q.length ∧ ∀ j,j∈q → j≠i → j∈r := by
  induction q with
  | nil => nomatch e
  | cons a q ih =>
    cases e with
    | head =>
      refine ⟨q,rfl,?_⟩
      intro j l t
      cases l with
      | head => exact (t rfl).elim
      | tail _ h => exact h
    | tail _ m =>
      obtain ⟨r,p,t⟩ := ih m
      refine ⟨a::r,congrArg Nat.succ p,?_⟩
      intro j l v
      cases l with
      | head => exact .head _
      | tail _ h => exact .tail _ (t j h v)

private theorem compareLen (xs ys : List α) (d : Distinct xs) (h : ∀ x,x∈xs → x∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨r,v,u⟩ := cut ys a (h _ (.head _))
    rw [←v]
    apply Nat.succ_le_succ (ih r d.2 _)
    intro x m
    exact u _ (h _ (.tail _ m)) (fun g=>d.1 (g ▸ m))
private theorem mlen (xs : List α) (f : α→β) : (xs.map f).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ h => exact congrArg Nat.succ h
private theorem inv (a b : Line) (l : a.bits.length=b.bits.length) : plus a (plus a b)=b := by
  have t (xs ys : List Bool) (e : xs.length=ys.length) : xorList xs (xorList xs ys)=ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> first | rfl | contradiction
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [xorList,xorList,ih ys (Nat.succ.inj e)]
        cases x <;> cases y <;> rfl
  dsimp only [plus]
  rw [t _ _ l]
  cases a with
  | mk _ p => cases b with
    | mk _ q => cases p <;> cases q <;> rfl

private theorem xlen (a b : List Bool) (l : a.length=b.length) :
    (xorList a b).length=b.length := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys => exact congrArg Nat.succ (ih ys (Nat.succ.inj l))

private theorem widthS (ts : List (Claim n)) (bs : List Bool) : (syndrome ts bs).bits.length=n := by
  have z (k) : (List.replicate k false).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.length_cons,ih]
  induction ts generalizing bs with
  | nil => exact z n
  | cons x xs ih =>
    cases bs with
    | nil => exact z n
    | cons b bs =>
      cases b with
      | false => exact ih bs
      | true => exact (xlen _ _ ((line_size x).trans (ih bs).symm)).trans (ih bs)


private theorem distinctKeys (ts : List (Claim n)) : Distinct (keys ts) := by
  have h (xs : List Line) (d : xs.Nodup) : Distinct xs := by
    induction xs with
    | nil => exact True.intro
    | cons a xs ih =>
      cases d with
      | cons p q => exact ⟨fun m=>p _ m rfl,ih q⟩
  exact h _ (keys_unique ts)

private theorem xorClosed {a b : Line} (u : a∈keys ts) (v : b∈keys ts) :
    plus a b∈keys ts := by
  obtain ⟨xs,l,rfl⟩ := (keys_exact ..).mp u
  obtain ⟨ys,r,rfl⟩ := (keys_exact ..).mp v
  have e := mlen ts pack
  obtain ⟨p,q⟩ := linear _ (wide ts) xs ys (l.trans e.symm) (r.trans e.symm)
  exact (keys_exact ..).mpr ⟨_,p.trans e,q⟩

private theorem keyWidth {a : Line} (p : a∈keys ts) : a.bits.length=n := by
  obtain ⟨bs,_,rfl⟩ := (keys_exact ..).mp p
  exact widthS .. 

private theorem step (x : Claim n) (ts : List (Claim n)) (a : Line) :
    a∈keys (x::ts) ↔ a∈keys ts ∨ a∈(keys ts).map (plus (pack x)) := by
  apply (keys_exact ..).trans
  constructor
  · rintro ⟨bs,l,rfl⟩
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have m := (keys_exact ts _).mpr ⟨bs,Nat.succ.inj l,rfl⟩
      cases b with
      | false => exact .inl m
      | true => exact .inr ((mapped ..).mpr ⟨_,m,rfl⟩)
  rintro (u|v)
  · obtain ⟨bs,l,rfl⟩ := (keys_exact ..).mp u
    exact ⟨false::bs,congrArg Nat.succ l,rfl⟩
  obtain ⟨b,h,rfl⟩ := (mapped ..).mp v
  obtain ⟨bs,l,rfl⟩ := (keys_exact ..).mp h
  exact ⟨true::bs,congrArg Nat.succ l,rfl⟩

theorem dependent_size (x : Claim n) (m : pack x∈keys ts) :
    (keys (x::ts)).length=(keys ts).length := by
  apply Nat.le_antisymm
  · apply compareLen _ _ (distinctKeys _)
    intro a u
    cases (step ..).mp u with
    | inl p => exact p
    | inr p =>
      obtain ⟨b,h,rfl⟩ := (mapped ..).mp p
      exact xorClosed m h
  exact compareLen _ _ (distinctKeys _) (fun a u=>(step ..).mpr (.inl u))

private theorem comm (x y : Line) : plus x y=plus y x := by
  have sw (a b : Bool) : Bool.xor a b=Bool.xor b a := by
    cases a <;> cases b <;> rfl
  have h (xs ys : List Bool) : xorList xs ys=xorList ys xs := by
    induction xs generalizing ys with
    | nil => cases ys <;> rfl
    | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => rw [xorList,xorList,sw,ih]
  dsimp only [plus]
  rw [sw,h]

theorem independent_size (x : Claim n) (m : pack x∉keys ts) :
    (keys (x::ts)).length=(keys ts).length+(keys ts).length := by
  let ys := keys ts ++ (keys ts).map (plus (pack x))
  have eq (a) : a∈keys (x::ts) ↔ a∈ys := (step ..).trans (cat ..).symm
  have invX (a) (p : a∈keys ts) : plus (pack x) (plus (pack x) a)=a :=
    inv _ _ ((line_size x).trans (keyWidth p).symm)
  have d : Distinct ys := by
    apply union _ _ (distinctKeys ts) (inject _ _ (distinctKeys ts) ?_)
    · intro a u v
      obtain ⟨b,h,rfl⟩ := (mapped ..).mp v
      apply m
      have w := xorClosed h u
      rw [comm (pack x) b,inv b (pack x) ((keyWidth h).trans (line_size x).symm)] at w
      exact w
    intro a p b q e
    exact (invX a p).symm.trans ((congrArg (plus (pack x)) e).trans (invX b q))
  have joined (xs ys : List Line) : (xs++ys).length=xs.length+ys.length := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons a xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add ..).symm
  have l : ys.length=(keys ts).length+(keys ts).length := by
    unfold ys
    rw [joined,mlen]
  exact (Nat.le_antisymm (compareLen _ _ (distinctKeys _) (fun a=>(eq a).mp))
    (compareLen _ _ d (fun a=>(eq a).mpr))).trans l

/-- Count augmented rows outside the span of their successors. RHS is
    part of the vector. This reference rank routine is not an accelerator. -/
def augRank : List (Claim n) → Nat
  | [] => 0
  | x::xs => match fetch (build xs) (pack x) with
    | none => augRank xs+1
    | some _ => augRank xs

theorem rank_size (ts : List (Claim n)) : (build ts).length=2^(augRank ts) := by
  have key (xs : List (Claim n)) : (keys xs).length=2^(augRank xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [augRank,build_exact]
      cases e : lookupS xs (pack x) with
      | none =>
        have m : pack x∉keys xs := by
          intro t
          obtain ⟨bs,l,h⟩ := (keys_exact ..).mp t
          exact (lookup_spec ..).1.mp e bs l h
        change _=2^(augRank xs+1)
        rw [independent_size x m,ih,Nat.pow_succ,Nat.mul_two]
      | some bs =>
        obtain ⟨l,h,_⟩ := (lookup_spec ..).2 bs e
        exact (dependent_size x ((keys_exact ..).mpr ⟨bs,l,h⟩)).trans ih
  exact (mlen (build ts) Prod.fst).symm.trans ((congrArg List.length (store_keys ts)).trans (key ts))

#print axioms dependent_size
#print axioms independent_size
#print axioms rank_size
#eval (augRank [ab,ab], augRank [ab,opposite ab], augRank [ab,ac,bc])
#eval ((build [ab,ab]).length, (build [ab,opposite ab]).length, (build [ab,ac,bc]).length)
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

