import PowerReceipt
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs : List (Claim n)} {a : Claim n}

/-- Right-to-left trace: each drop is explained only by already retained originals;
    each keep is separated by a witness satisfying the retained tail but rejecting the candidate. -/
inductive Trace : List (Claim n) → List (Claim n) → Type where
  | start : Trace [] []
  | keep {ts rs a} (prev : Trace ts rs) (f : Row n) (ok : Fits rs f) (no : ¬Holds a f) :
      Trace (a::ts) (a::rs)
  | drop {ts rs a} (prev : Trace ts rs) (bs : List Bool) (ok : ProofOf rs a bs) :
      Trace (a::ts) rs

theorem Trace.subset (p : Trace ts rs) : ∀ x,x∈rs → x∈ts := by
  induction p with
  | start => exact fun _ h=>h
  | keep _ _ _ _ ih =>
    intro x m
    cases m with
    | head => exact .head _
    | tail _ l => exact .tail _ (ih _ l)
  | drop _ _ _ ih => exact fun _ m=>.tail _ (ih _ m)

theorem Trace.equiv (p : Trace ts rs) (bin : Binary ts) (f : Row n) : Fits ts f ↔ Fits rs f := by
  refine ⟨fun g x m=>g x (p.subset x m),?_⟩
  induction p with
  | start => exact fun g=>g
  | keep _ _ _ _ ih =>
    intro g x m
    cases m with
    | head => exact g _ (.head _)
    | tail _ l => exact ih (fun y k=>bin y (.tail _ k)) (fun y k=>g y (.tail _ k)) x l
  | @drop ts rs a prev bs ok ih =>
    intro g x m
    cases m with
    | head => exact proof_sound rs a (fun y k=>bin y (.tail _ (prev.subset _ k))) (bin a (.head _)) bs ok f g
    | tail _ l => exact ih (fun y k=>bin y (.tail _ k)) g x l

def prune : (ts : List (Claim n)) → Binary ts → (z : Row n) → Fits ts z → Σ rs, Trace ts rs
  | [],_,_,_ => ⟨[],.start⟩
  | a::ts,bin,z,g =>
    have b : Binary ts := fun t m=>bin t (.tail _ m)
    let ⟨rs,p⟩ := prune ts b z (fun t m=>g t (.tail _ m))
    have c : Binary rs := fun t m=>b t (p.subset t m)
    match inspect rs a c (bin a (.head _)) with
    | .counter f yes no => ⟨a::rs,.keep p f yes no⟩
    | .direct bs h => ⟨rs,.drop p bs h⟩
    | .conflict bs h => False.elim (check_sound rs c bs h z (fun t m=>g t (.tail _ (p.subset t m))))

inductive Compression (ts : List (Claim n)) where
  | feasible (z : Row n) (ok : Fits ts z) (rs : List (Claim n)) (p : Trace ts rs)
  | infeasible (bs : List Bool) (ok : checkMask n (ts.map pack) bs=true)

def compress (ts : List (Claim n)) (bin : Binary ts) : Compression ts :=
  match e : decideSource ts bin with
  | .inl f =>
    have ok := (branches ts bin).1 f e
    let ⟨rs,p⟩ := prune ts bin f ok
    .feasible f ok rs p
  | .inr b => .infeasible b.val b.property
#print axioms Trace.subset
#print axioms Trace.equiv
#print axioms prune
#print axioms compress

private theorem mlength (xs : List (Claim n)) : (xs.map pack).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem first (rs : List (Claim n)) (a : Claim n) (cs : List Bool) (l : cs.length=rs.length)
    (z : (sumMask n ((a::rs).map pack) (true::cs)).bits=List.replicate n false)
    (r : (sumMask n ((a::rs).map pack) (true::cs)).rhs=false) : ProofOf rs a cs := by
  apply peel rs a cs
  unfold checkMask
  rw [List.map_cons,opposite_pack,List.length_cons,List.length_cons,mlength,l,decide_eq_true rfl]
  change Bool.xor (pack a).rhs (sumMask n (rs.map pack) cs).rhs=false at r
  have t : Bool.xor (!(pack a).rhs) (sumMask n (rs.map pack) cs).rhs=true := by
    generalize (pack a).rhs=u at r ⊢
    generalize (sumMask n (rs.map pack) cs).rhs=v at r ⊢
    cases u <;> cases v <;> first | rfl | contradiction
  rw [sumMask,if_pos rfl]
  dsimp only [plus]
  change xorList (pack a).bits (sumMask n (rs.map pack) cs).bits=List.replicate n false at z
  rw [t,decide_eq_true z]
  rfl

/-- No nonempty selection of retained coefficient vectors XORs to zero.
    This counts the input coefficients only, without the affine RHS. -/
def Independent (rs : List (Claim n)) :=
  ∀ bs : List Bool,bs.length=rs.length →
    (sumMask n (rs.map pack) bs).bits=List.replicate n false → bs=List.replicate rs.length false

theorem Trace.independent (p : Trace ts rs) (bin : Binary ts) (z : Row n) (ok : Fits ts z) :
    Independent rs := by
  induction p with
  | start =>
    intro bs l _
    cases bs with
    | nil => rfl
    | cons _ _ => contradiction
  | drop _ _ _ ih => exact ih (fun x m=>bin x (.tail _ m)) (fun x m=>ok x (.tail _ m))
  | @keep ts rs a prev f yes no ih =>
    have b : Binary rs := fun x m=>bin x (.tail _ (prev.subset x m))
    intro bs l h
    cases bs with
    | nil => contradiction
    | cons c cs =>
      have k := Nat.succ.inj (show cs.length+1=rs.length+1 from l)
      cases c with
      | false =>
        rw [List.length_cons,List.replicate_succ]
        exact congrArg (List.cons false) (ih (fun x m=>bin x (.tail _ m)) (fun x m=>ok x (.tail _ m)) cs k h)
      | true =>
        apply False.elim
        cases e : (sumMask n ((a::rs).map pack) (true::cs)).rhs with
        | false => exact no (proof_sound rs a b (bin a (.head _)) cs (first rs a cs k h e) f yes)
        | true =>
          have t : checkMask n ((a::rs).map pack) (true::cs)=true := by
            unfold checkMask
            rw [mlength,l,e,decide_eq_true h,decide_eq_true rfl]
            rfl
          have g := Trace.keep (a:=a) prev f yes no
          exact check_sound (a::rs) (fun x m=>bin x (g.subset _ m)) _ t z (fun x m=>ok x (g.subset _ m))
#print axioms Trace.independent

theorem Trace.spans (p : Trace ts rs) (bin : Binary ts) (z : Row n) (ok : Fits ts z)
    (x : Claim n) (m : x∈ts) : ∃ bs,ProofOf rs x bs :=
  (span_exact rs x (fun y k=>bin y (p.subset _ k)) (bin x m) z ((p.equiv bin z).mp ok)).mp
    (fun f g=>(p.equiv bin f).mpr g x m)

def Trace.notes : {ts rs : List (Claim n)} → Trace ts rs → List Receipt
  | _,_,.start => []
  | _,_,.keep prev f _ _ => .counter (tab f n (Nat.le_refl _)) :: prev.notes
  | _,_,.drop prev bs _ => .direct bs :: prev.notes

theorem Trace.test (p : Trace ts rs) (bin : Binary ts) :
    match p with
    | .start => True
    | @Trace.keep _ _ xs a _ f _ _ =>
        verify n (xs.map pack) (pack a) (.counter (tab f n (Nat.le_refl _)))=true
    | @Trace.drop _ _ xs a _ bs _ =>
        verify n (xs.map pack) (pack a) (.direct bs)=true := by
  cases p with
  | start => exact True.intro
  | @keep ts rs a prev f yes no =>
    exact accepts rs a (fun y m=>bin y (.tail _ (prev.subset _ m))) (bin _ (.head _)) (.counter f yes no)
  | @drop ts rs a prev bs h =>
    exact accepts rs a (fun y m=>bin y (.tail _ (prev.subset _ m))) (bin _ (.head _)) (.direct bs h)

def report (ts : List (Claim n)) (bin : Binary ts) :=
  match compress ts bin with
  | .feasible _ _ rs p => (some rs.length,p.notes)
  | .infeasible bs _ => (none,[Receipt.conflict bs])

private theorem three (x y z : Claim n) (dx : x.row.d=2) (dy : y.row.d=2) (dz : z.row.d=2) :
    Binary [x,y,z] := by
  intro t h
  cases h with
  | head => exact dx
  | tail _ h =>
    cases h with
    | head => exact dy
    | tail _ h =>
      cases h with
      | head => exact dz
      | tail _ h => contradiction

#print axioms Trace.spans
#print axioms Trace.test
#eval report [opposite ac,ab,bc] (three _ _ _ rfl rfl rfl)
#eval report [ab,bc,ac] (three _ _ _ rfl rfl rfl)
#eval report [ab,ab,ab] (three _ _ _ rfl rfl rfl)
#eval report (n:=0) [] (fun _ m=>nomatch m)
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
