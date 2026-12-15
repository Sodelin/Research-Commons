import PowerRank
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs : List (Claim n)}

def clash (n : Nat) : Claim n := pair .blank .blank 1

theorem clash_row (n : Nat) : pack (clash n)=⟨List.replicate n false,true⟩ := by
  have t (k) (l : k≤n) : tab (coeff (clash n)) k l=List.replicate k false := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,tab,ih];rfl
  unfold pack
  rw [t]
  rfl

theorem clash_binary (n : Nat) : Binary [clash n] := by
  intro t h
  cases h with
  | head => rfl
  | tail _ m => contradiction

/-- The replacement checks without running elimination, including when n is zero. -/
theorem clash_check (n : Nat) : checkMask n ([clash n].map pack) [true]=true := by
  have z (k : Nat) : xorList (List.replicate k false) (List.replicate k false)=List.replicate k false := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,xorList,ih];rfl
  unfold checkMask
  rw [List.map_cons,clash_row]
  change (true && true && decide (xorList (List.replicate n false)
    (List.replicate n false)=List.replicate n false))=true
  rw [z,decide_eq_true rfl]
  rfl

theorem clash_derived (bs : List Bool) (h : checkMask n (ts.map pack) bs=true) :
    ProofOf ts (clash n) bs := by
  have len (xs : List (Claim n)) : (xs.map pack).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  have both (x y : Bool) (e : (x && y)=true) : x=true ∧ y=true := by
    cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | contradiction
  have b := of_decide_eq_true (both _ _ h).2
  have r := (both _ _ (both _ _ h).1).2
  refine ⟨(mask_length _ _ h).trans (len ts),?_⟩
  rw [clash_row]
  generalize sumMask n (ts.map pack) bs=u at b r ⊢
  cases u with
  | mk xs y =>
    change xs=List.replicate n false at b
    change y=true at r
    rw [b,r]

def replacement {ts : List (Claim n)} : Compression ts → List (Claim n)
  | .feasible _ _ rs _ => rs
  | .infeasible _ _ => [clash n]

structure Optimal (ts rs : List (Claim n)) : Prop where
  binary : Binary rs
  equiv : ∀ f,Fits ts f ↔ Fits rs f
  source : ∀ a,a∈rs → ∃ bs,ProofOf ts a bs
  least : ∀ us : List (Claim n),Binary us → (∀ f,Fits us f ↔ Fits ts f) → rs.length≤us.length

theorem infeasible_price (bin : Binary ts) (bs : List Bool) (h : checkMask n (ts.map pack) bs=true) :
    Optimal ts [clash n] := by
  have bad := check_sound ts bin bs h
  have no := check_sound _ (clash_binary n) _ (clash_check n)
  refine ⟨clash_binary n,fun f=>⟨fun g=>False.elim (bad f g),fun g=>False.elim (no f g)⟩,?_,?_⟩
  · intro a m
    cases m with
    | head => exact ⟨bs,clash_derived bs h⟩
    | tail _ t => contradiction
  intro us _ e
  cases us with
  | nil => exact False.elim (bad _ ((e (fun _=>false)).mp (fun _ m=>nomatch m)))
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem optimal_replacement (bin : Binary ts) (p : Compression ts) : Optimal ts (replacement p) := by
  cases p with
  | infeasible bs h => exact infeasible_price bin bs h
  | feasible z ok rs t =>
    refine ⟨fun _ m=>bin _ (t.subset _ m),t.equiv bin,?_,?_⟩
    · intro a m
      exact (span_exact ts a bin (bin a (t.subset _ m)) z ok).mp (fun _ g=>g a (t.subset _ m))
    exact fun us b e=>t.minimal bin us b z ((e z).mpr ok) (fun f=>(e f).mp)

/-- Minimal among *all* affine parity presentations on these n inputs. -/
def canonicalSize (ts : List (Claim n)) (bin : Binary ts) := (replacement (compress ts bin)).length

theorem exact_row_price (ts : List (Claim n)) (bin : Binary ts) (k : Nat) :
    canonicalSize ts bin≤k ↔
      ∃ us : List (Claim n),Binary us ∧ (∀ f,Fits us f ↔ Fits ts f) ∧ us.length≤k := by
  have o := optimal_replacement bin (compress ts bin)
  constructor
  · exact fun h=>⟨_,o.binary,fun f=>(o.equiv f).symm,h⟩
  rintro ⟨us,b,e,l⟩
  exact Nat.le_trans (o.least us b e) l
#print axioms clash_row
#print axioms clash_check
#print axioms clash_derived
#print axioms infeasible_price
#print axioms optimal_replacement
#print axioms exact_row_price

theorem impossible_one (ts : List (Claim n)) (bin : Binary ts) (h : ∀ f,¬Fits ts f) :
    canonicalSize ts bin=1 := by
  unfold canonicalSize
  cases compress ts bin with
  | feasible z ok _ _ => exact False.elim (h z ok)
  | infeasible _ _ => rfl

private theorem cycleBin : Binary [ab,bc,ac] := by
  intro t m
  cases m with
  | head => rfl
  | tail _ k =>
    cases k with
    | head => rfl
    | tail _ l =>
      cases l with
      | head => rfl
      | tail _ h => contradiction

/-- Every original-only presentation of the inconsistent triangle must include
    each of its three distinct rows, unlike the synthesized singleton. -/
theorem triangle (us : List (Claim 3)) (sub : ∀ t,t∈us → t∈[ab,bc,ac]) (bad : ∀ f,¬Fits us f) :
    canonicalSize [ab,bc,ac] cycleBin=1 ∧ ab∈us ∧ bc∈us ∧ ac∈us := by
  have force (t : Claim 3) (f : Row 3) (g : ∀ r,r∈[ab,bc,ac] → r=t ∨ Holds r f) : t∈us := by
    have aux (qs : List (Claim 3)) (s : ∀ r,r∈qs → r∈[ab,bc,ac]) : t∈qs ∨ Fits qs f := by
      induction qs with
      | nil => exact Or.inr (fun _ e=>nomatch e)
      | cons a qs ih =>
        cases g a (s _ (.head _)) with
        | inl e => exact Or.inl (e ▸ (show a∈a::qs from .head _))
        | inr e =>
          cases ih (fun _ m=>s _ (.tail _ m)) with
          | inl h => exact Or.inl (.tail _ h)
          | inr h =>
            apply Or.inr
            intro x j
            cases j with
            | head => exact e
            | tail _ l => exact h x l
    exact (aux us sub).elim id (fun v=>False.elim (bad f v))
  refine ⟨impossible_one _ cycleBin cycle_conflict,force ab (fun i=>decide (i.val=0)) ?_,
    force bc (fun i=>decide (i.val=2)) ?_,force ac (fun _=>false) ?_⟩
  all_goals
    intro r m
    cases m with
    | head => first | exact Or.inl rfl | exact Or.inr ((answer_ok ..).mp rfl)
    | tail _ l =>
      cases l with
      | head => first | exact Or.inl rfl | exact Or.inr ((answer_ok ..).mp rfl)
      | tail _ h =>
        cases h with
        | head => first | exact Or.inl rfl | exact Or.inr ((answer_ok ..).mp rfl)
        | tail _ k => contradiction

#print axioms impossible_one
#print axioms triangle
#eval [canonicalSize (n:=0) [] (fun _ m=>nomatch m),
       canonicalSize [clash 0] (clash_binary _),canonicalSize [ab,bc,ac] cycleBin]
#eval [0,3,10].map (fun n=>checkMask n ([clash n].map pack) [true])
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
