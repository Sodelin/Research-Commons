import PowerChoiceDelta
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts : List (Claim n)}

private theorem mlen {α β : Type} (xs : List α) (f : α→β) : (xs.map f).length=xs.length := by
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


private theorem present (t : Line) : (∃ bs,fetch (build ts) t=some bs) ↔ t∈keys ts := by
  rw [build_exact]
  constructor
  · rintro ⟨bs,h⟩
    obtain ⟨l,e,_⟩ := (lookup_spec ts t).2 bs h
    exact (keys_exact ts t).mpr ⟨bs,l,e⟩
  intro h
  obtain ⟨bs,l,e⟩ := (keys_exact ts t).mp h
  cases r : lookupS ts t with
  | none => exact False.elim ((lookup_spec ts t).1.mp r bs l e)
  | some m => exact ⟨m,rfl⟩

private theorem missing (t : Line) : fetch (build ts) t=none ↔ t∉keys ts := by
  constructor
  · intro e h
    obtain ⟨b,q⟩ := (present t).mpr h
    rw [e] at q
    contradiction
  intro no
  cases e : fetch (build ts) t with
  | none => rfl
  | some bs => exact False.elim (no ((present t).mp ⟨bs,e⟩))

/-- Every reachable target has at least one available predecessor. -/
theorem branch_available (x : Claim n) (t : Line) (h : t∈keys (x::ts)) :
    (∃ bs,fetch (build ts) t=some bs) ∨
    (∃ bs,fetch (build ts) (plus (pack x) t)=some bs) := by
  cases (step x ts t).mp h with
  | inl u => exact .inl ((present _).mpr u)
  | inr u =>
    obtain ⟨z,m,rfl⟩ := (mapped ..).mp u
    exact .inr ((present _).mpr ((inv _ _ ((line_size x).trans (keyWidth m).symm)).symm ▸ m))

/-- On a reachable target, both predecessors exist iff the augmented row
    was already reachable. This includes the RHS bit in the criterion. -/
theorem both_available (x : Claim n) (t : Line) (h : t∈keys (x::ts)) :
    ((∃ bs,fetch (build ts) t=some bs) ∧
      (∃ bs,fetch (build ts) (plus (pack x) t)=some bs)) ↔ pack x∈keys ts := by
  constructor
  · rintro ⟨u,v⟩
    have c := xorClosed ((present _).mp u) ((present _).mp v)
    have w := keyWidth ((present _).mp u)
    rw [comm (pack x) t,inv _ _ (w.trans (line_size x).symm)] at c
    exact c
  intro xh
  have get (u : Line) (m : u∈keys ts) := xorClosed xh m
  cases branch_available x t h with
  | inl q => exact ⟨q,(present _).mpr (get _ ((present _).mp q))⟩
  | inr q =>
    have r := get _ ((present _).mp q)
    have l : t.bits.length=n := keyWidth h
    rw [inv _ _ ((line_size x).trans l.symm)] at r
    exact ⟨(present _).mpr r,q⟩

private theorem growKeys (x : Claim n) (ts : List (Claim n)) :
    grow (pack x) ((build ts).map Prod.fst)=keys (x::ts) := by
  rw [store_keys]
  rfl

/-- Actual transmitted decision bits, excluding framing. -/
theorem choice_layer_cost (x : Claim n) (ts : List (Claim n)) :
    (squeezeTags (build ts) x (grow (pack x) ((build ts).map Prod.fst))).length =
      match fetch (build ts) (pack x) with
      | none => 0
      | some _ => 2^augRank ts := by
  rw [growKeys]
  cases e : fetch (build ts) (pack x) with
  | none =>
    have h := (missing (pack x)).mp e
    have z := all_forced (build ts) x (keys (x::ts)) (by
      intro t u
      cases j : fetch (build ts) t with
      | none => exact .inl rfl
      | some bs =>
        apply Or.inr
        apply (missing _).mpr
        intro v
        exact h ((both_available x t u).mp ⟨⟨bs,j⟩,(present _).mpr v⟩))
    rw [z]
    rfl
  | some bs =>
    have xh := (present (pack x)).mp ⟨bs,e⟩
    have count (ks : List Line) (h : ∀ t,t∈ks → t∈keys (x::ts)) :
        (squeezeTags (build ts) x ks).length=ks.length := by
      induction ks with
      | nil => rfl
      | cons t ks ih =>
        obtain ⟨⟨u,g⟩,⟨v,q⟩⟩ := (both_available x t (h _ (.head _))).mpr xh
        have f := ih (fun t m=>h t (.tail _ m))
        have k : squeezeTags (build ts) x (t::ks)=
          decide (weight v+1<weight u)::squeezeTags (build ts) x ks := by
          rw [squeezeTags]
          change (match (fetch (build ts) t,fetch (build ts) (plus (pack x) t)) with
            | (some b,some c) => decide (weight c+1<weight b)::squeezeTags (build ts) x ks
            | _ => squeezeTags (build ts) x ks)=_
          rw [g,q]
        rw [k]
        exact congrArg Nat.succ f
    rw [count _ (fun _ j=>j),dependent_size x xh,←store_keys,mlen,rank_size]

#print axioms branch_available
#print axioms both_available
#print axioms choice_layer_cost
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

