import PowerUpdate
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat}

namespace Sparse
private theorem same (x y : Line) : sameLine x y=true ↔ x=y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      change (decide (a=c) && decide (b=d))=true ↔ _
      constructor
      · intro h
        have both (i j : Bool) (t : (i && j)=true) : i=true ∧ j=true := by
          cases i <;> cases j <;> first | exact ⟨rfl,rfl⟩ | contradiction
        obtain ⟨p,q⟩ := both _ _ h
        rw [of_decide_eq_true p,of_decide_eq_true q]
      intro e
      cases e
      rw [decide_eq_true rfl,decide_eq_true rfl]
      rfl

private instance eqLine : DecidableEq Line := fun x y=>
  if h : sameLine x y=true then isTrue ((same ..).mp h) else isFalse (fun e=>h ((same ..).mpr e))

private def memberD (x : Line) : (xs : List Line) → Decidable (x∈xs)
  | [] => isFalse (fun m=>nomatch m)
  | y::ys =>
    if h : x=y then isTrue (by rw [h]; exact .head _)
    else match memberD x ys with
    | isTrue p => isTrue (.tail _ p)
    | isFalse p => isFalse (by
        intro m
        cases m with
        | head => exact h rfl
        | tail _ q => exact p q)

private instance (priority := 2000) memD (x : Line) (xs : List Line) : Decidable (x∈xs) := memberD x xs

def extra (x : Line) (xs : List Line) := if x∈xs then xs else x::xs

def grow (x : Line) : List Line → List Line
  | [] => []
  | a::xs => extra a (extra (plus x a) (grow x xs))

def keys : List (Claim n) → List Line
  | [] => [blank n]
  | x::ts => grow (pack x) (keys ts)

private theorem member (t x : Line) (xs : List Line) : t∈extra x xs ↔ t=x ∨ t∈xs := by
  unfold extra
  split
  next h => exact ⟨Or.inr,fun y=>y.elim (fun e=>e.symm ▸ h) id⟩
  constructor
  · intro m
    cases m with
    | head => exact .inl rfl
    | tail _ p => exact .inr p
  rintro (rfl|h)
  · exact .head _
  exact .tail _ h

private theorem grow_ok (t x : Line) (xs : List Line) :
    t∈grow x xs ↔ ∃ a,a∈xs ∧ (t=a ∨ t=plus x a) := by
  induction xs with
  | nil => exact ⟨fun h=>(nomatch h),by rintro ⟨_,h,_⟩;contradiction⟩
  | cons a xs ih =>
    rw [grow]
    apply (member ..).trans
    constructor
    · rintro (e|m)
      · exact ⟨a,.head _,.inl e⟩
      cases (member ..).mp m with
      | inl e => exact ⟨a,.head _,.inr e⟩
      | inr h =>
        obtain ⟨b,l,v⟩ := ih.mp h
        exact ⟨b,.tail _ l,v⟩
    rintro ⟨b,m,v⟩
    cases m with
    | head => exact v.elim Or.inl (fun e=>.inr ((member ..).mpr (.inl e)))
    | tail _ h => exact .inr ((member ..).mpr (.inr (ih.mpr ⟨_,h,v⟩)))

theorem keys_exact (ts : List (Claim n)) (t : Line) :
    t∈keys ts ↔ ∃ bs,bs.length=ts.length ∧ syndrome ts bs=t := by
  induction ts generalizing t with
  | nil =>
    constructor
    · intro m
      change t∈[blank n] at m
      cases m with
      | head => exact ⟨[],rfl,rfl⟩
      | tail _ h => contradiction
    rintro ⟨bs,l,rfl⟩
    cases bs with
    | nil => exact .head _
    | cons _ _ => contradiction
  | cons x ts ih =>
    rw [keys]
    apply (grow_ok ..).trans
    constructor
    · rintro ⟨a,m,e⟩
      obtain ⟨bs,l,rfl⟩ := (ih a).mp m
      cases e with
      | inl h => exact ⟨false::bs,congrArg Nat.succ l,h.symm⟩
      | inr h => exact ⟨true::bs,congrArg Nat.succ l,h.symm⟩
    rintro ⟨bs,l,rfl⟩
    cases bs with
    | nil => contradiction
    | cons b bs =>
      refine ⟨_,(ih _).mpr ⟨bs,Nat.succ.inj l,rfl⟩,?_⟩
      cases b with
      | false => exact .inl rfl
      | true => exact .inr rfl

private theorem fresh (x : Line) (xs : List Line) (h : xs.Nodup) : (extra x xs).Nodup := by
  unfold extra
  split
  · exact h
  next p => exact .cons (fun _ m e=>p (e.symm ▸ m)) h

theorem keys_unique (ts : List (Claim n)) : (keys ts).Nodup := by
  cases ts with
  | nil => exact .cons (fun _ m=>nomatch m) .nil
  | cons x ts =>
    rw [keys]
    generalize keys ts=xs
    induction xs with
    | nil => exact .nil
    | cons a xs ih => exact fresh a _ (fresh _ _ ih)

private theorem cost (x : Line) (xs : List Line) : (extra x xs).length≤xs.length+1 := by
  unfold extra
  split
  · exact Nat.le_succ _
  exact Nat.le_refl _

theorem keys_bound (ts : List (Claim n)) : (keys ts).length≤2^ts.length := by
  have bound (x : Line) (xs : List Line) : (grow x xs).length≤xs.length+xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih =>
      rw [grow,List.length_cons,Nat.succ_add]
      exact Nat.le_trans (cost ..) (Nat.succ_le_succ (Nat.le_trans (cost ..) (Nat.succ_le_succ ih)))
  induction ts with
  | nil => exact Nat.le_refl _
  | cons x ts ih =>
    rw [keys,List.length_cons,Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans (bound ..) (Nat.add_le_add ih ih)

abbrev Store := List (Line × Option (List Bool))
def stamp (xs : List Line) (f : Line → Option (List Bool)) : Store :=
  xs.map (fun t=>(t,f t))

def fetch : Store → Line → Option (List Bool)
  | [],_ => none
  | (a,b)::xs,t => if t=a then b else fetch xs t

def build : List (Claim n) → Store
  | [] => [(blank n,some [])]
  | x::ts =>
    let old := build ts
    stamp (grow (pack x) (old.map Prod.fst)) (updateS (fetch old) x)

theorem store_keys (ts : List (Claim n)) : (build ts).map Prod.fst=keys ts := by
  have m (xs : List Line) (f : Line → Option (List Bool)) :
      (stamp xs f).map Prod.fst=xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (List.cons a) ih
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    rw [build,keys]
    rw [m,ih]

private theorem read (xs : List Line) (f : Line → Option (List Bool)) (t : Line) :
    fetch (stamp xs f) t=if t∈xs then f t else none := by
  induction xs with
  | nil => exact (if_neg (fun m=>nomatch m)).symm
  | cons a xs ih =>
    change (if t=a then f a else fetch (stamp xs f) t)=_
    by_cases e : t=a
    · subst t
      rw [if_pos rfl,if_pos (show a∈a::xs from .head _)]
    rw [if_neg e,ih]
    by_cases m : t∈xs
    · rw [if_pos m,if_pos (show t∈a::xs from .tail _ m)]
    have no : t∉a::xs := by
      intro h
      cases h with
      | head => exact e rfl
      | tail _ h => exact m h
    rw [if_neg m,if_neg no]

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

theorem build_exact (ts : List (Claim n)) (t : Line) : fetch (build ts) t=lookupS ts t := by
  induction ts generalizing t with
  | nil =>
    change (if t=blank n then some [] else none)=_
    split
    next e =>
      subst t
      cases a : lookupS ([] : List (Claim n)) (blank n) with
      | none => exact False.elim ((lookup_spec _ _).1.mp a [] rfl rfl)
      | some bs =>
        have l := ((lookup_spec _ _).2 bs a).1
        cases bs with
        | nil => rfl
        | cons _ _ => contradiction
    next e =>
      symm
      apply (lookup_spec ..).1.mpr
      intro bs l h
      cases bs with
      | nil => exact e h.symm
      | cons _ _ => contradiction
  | cons x ts ih =>
    rw [build]
    rw [read,store_keys,←keys]
    split
    next m =>
      obtain ⟨bs,_,rfl⟩ := (keys_exact ..).mp m
      rw [update_exact _ _ _ (widthS ..)]
      unfold updateS
      rw [ih,ih]
    next m =>
      symm
      apply (lookup_spec ..).1.mpr
      exact fun bs l e=>m ((keys_exact ..).mpr ⟨bs,l,e⟩)

#print axioms keys_exact
#print axioms keys_unique
#print axioms keys_bound
#print axioms store_keys
#print axioms build_exact
#eval (build [ab,ab,ab,ab,ab]).length
#eval (build [ab,ac,bc]).length
#eval fetch (build [ab,ab,ac]) (pack ab)
#eval fetch (build [ab,ac,bc]) (pack (clash 3))
end Sparse
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once

