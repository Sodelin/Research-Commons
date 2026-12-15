import PowerLookup
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat}

/-- Skip wins ties, including the tie between two different positional masks. -/
def bestBranch : Option (List Bool) → Option (List Bool) → Option (List Bool)
  | none,none => none
  | some a,none => some (false::a)
  | none,some b => some (true::b)
  | some a,some b => if weight a≤weight b+1 then some (false::a) else some (true::b)

theorem branch_eq (x : Claim n) (ts : List (Claim n)) (test : Line → Bool) :
    (cheapestMask (x::ts) test).result=bestBranch (cheapestMask ts test).result
      (cheapestMask ts (fun y=>test (plus (pack x) y))).result := by
  rw [cheapestMask]
  cases cheapestMask ts test <;> cases cheapestMask ts (fun y=>test (plus (pack x) y)) <;>
    first | rfl | skip
  rename_i a _ _ b _ _
  dsimp +autoUnfold only [Cheapest.result,bestBranch]
  by_cases e : weight a≤weight b+1
  · rw [if_pos e,dif_pos e]
    rfl
  rw [if_neg e,dif_neg e]
  rfl

private theorem lenPlus (a b : Line) (la : a.bits.length=n) (lb : b.bits.length=n) :
    (plus a b).bits.length=n := by
  have t (n : Nat) (xs ys : List Bool) (l : xs.length=n) (r : ys.length=n) :
      (xorList xs ys).length=n := by
    induction n generalizing xs ys with
    | zero => cases xs <;> cases ys <;> first | rfl | contradiction
    | succ k ih =>
      cases xs with
      | nil => contradiction
      | cons _ xs =>
        cases ys with
        | nil => contradiction
        | cons _ ys => exact congrArg Nat.succ (ih xs ys (Nat.succ.inj l) (Nat.succ.inj r))
  exact t n _ _ la lb

private theorem congrTest (ts : List (Claim n)) (p q : Line → Bool)
    (h : ∀ t : Line,t.bits.length=n → p t=q t) :
    (cheapestMask ts p).result=(cheapestMask ts q).result := by
  induction ts generalizing p q with
  | nil =>
    have l (k) : (List.replicate k false).length=k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ,List.length_cons,ih]
    have t := h (blank n) (l _)
    rw [cheapestMask,cheapestMask]
    split <;> split <;> first | rfl | (exfalso; solve | apply_assumption; rw [t]; assumption | apply_assumption; rw [←t]; assumption)
  | cons x ts ih =>
    rw [branch_eq,branch_eq,ih p q h]
    exact congrArg (bestBranch _) (ih _ _ (fun t l=>h _ (lenPlus _ _ (line_size x) l)))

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

def updateS (old : Line → Option (List Bool)) (x : Claim n) (t : Line) :=
  bestBranch (old t) (old (plus (pack x) t))

theorem update_exact (ts : List (Claim n)) (x : Claim n) (t : Line) (l : t.bits.length=n) :
    lookupS (x::ts) t=updateS (lookupS ts) x t := by
  unfold updateS lookupS
  rw [branch_eq]
  apply congrArg (bestBranch _)
  apply congrTest
  intro y r
  have iff : sameLine (plus (pack x) y) t=true ↔ sameLine y (plus (pack x) t)=true := by
    apply (same ..).trans
    apply Iff.trans _ (same ..).symm
    constructor
    · intro e
      rw [←e,inv _ _ ((line_size x).trans r.symm)]
    intro e
    rw [e,inv _ _ ((line_size x).trans l.symm)]
  change sameLine (plus (pack x) y) t=sameLine y (plus (pack x) t)
  cases a : sameLine (plus (pack x) y) t with
  | true => exact (iff.mp a).symm
  | false =>
    cases b : sameLine y (plus (pack x) t) with
    | true => exact a.symm.trans (iff.mpr b)
    | false => rfl

#print axioms branch_eq
#print axioms update_exact
#eval updateS (lookupS [ab,ac]) ab (pack ab)
#eval updateS (lookupS [ab,ac]) bc (pack (clash 3))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once

