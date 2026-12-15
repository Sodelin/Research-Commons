import PowerPanelProject
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel
variable {n m : Nat}
-- Local dot algebra reused from the original positional checker.
private theorem mix (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem zeros (k : Nat) : (List.replicate k false).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.length_cons,ih]

private theorem blank_dot (f : Row n) (k) (h : k≤n) :
    dot f k h (List.replicate k false)=false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,dot,ih];cases f ⟨k,h⟩ <;> rfl

private theorem combine_dot (f : Row n) (k) (h : k≤n) (a b : List Bool)
    (x : a.length=k) (y : b.length=k) :
    (xorList a b).length=k ∧ dot f k h (xorList a b)=Bool.xor (dot f k h a) (dot f k h b) := by
  induction k generalizing a b with
  | zero => cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction
  | succ k ih =>
    cases a with
    | nil => contradiction
    | cons a xs =>
      cases b with
      | nil => contradiction
      | cons b ys =>
        obtain ⟨l,r⟩ := ih (Nat.le_of_lt h) xs ys (Nat.succ.inj x) (Nat.succ.inj y)
        rw [xorList,List.length_cons,l,dot,dot,dot,r,mix (dot ..) (f _ && _) (dot ..) (f _ && _)]
        cases f ⟨k,h⟩ <;> exact ⟨rfl,rfl⟩


private theorem congrDot (f g : Row n) (k) (h : k≤n) (xs : List Bool)
    (e : ∀ i : Fin n,i.val<k → f i=g i) : dot f k h xs=dot g k h xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [dot,dot,ih _ xs (fun i a=>e i (Nat.lt_succ_of_lt a)),e ⟨k,h⟩ (Nat.lt_succ_self _)]

private theorem trivialDot (k) (h : k≤n) (xs : List Bool) (l : xs.length=k)
    (e : ∀ f : Row n,dot f k h xs=false) : xs=List.replicate k false := by
  induction k generalizing xs with
  | zero => cases xs <;> first | rfl | contradiction
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have z : ∀ f : Row n,dot f k (Nat.le_of_lt h) xs=false := by
        intro f
        let g : Row n := fun i=>if i.val=k then false else f i
        have w := e g
        rw [dot] at w
        have u : g ⟨k,h⟩=false := if_pos rfl
        rw [u] at w
        rw [congrDot f g k _ xs (fun i r=>(if_neg (Nat.ne_of_lt r)).symm)]
        cases b : dot g k (Nat.le_of_lt h) xs <;> rw [b] at w <;> first | rfl | contradiction
      have v := e (fun _=>true)
      rw [dot,z] at v
      rw [List.replicate_succ,ih _ xs (Nat.succ.inj l) z]
      cases x <;> first | rfl | contradiction

def residual (r : Line) (f : Row n) :=
  Bool.xor (dot f n (Nat.le_refl _) r.bits) r.rhs

private theorem clash_test (r : Line) (w : r.bits.length=n) :
    (r.rhs && decide (r.bits=List.replicate n false))=true ↔ ∀ f : Row n,residual r f=true := by
  constructor
  · intro a f
    cases q : r.rhs <;> rw [q] at a
    · contradiction
    have t : decide (r.bits=List.replicate n false)=true := a
    unfold residual
    rw [of_decide_eq_true t,blank_dot,q]
    rfl
  intro h
  unfold residual at h
  have zero (k) (l : k≤n) (xs : List Bool) : dot (fun _=>false) k l xs=false := by
    induction k generalizing xs with
    | zero => rfl
    | succ k ih =>
      cases xs with
      | nil => rfl
      | cons a xs => rw [dot,ih];rfl
  have q := h (fun _=>false)
  rw [zero] at q
  cases t : r.rhs <;> rw [t] at q
  · contradiction
  apply decide_eq_true
  apply trivialDot n (Nat.le_refl _) _ w
  intro f
  have a := h f
  rw [t] at a
  cases u : dot f n (Nat.le_refl _) r.bits <;> rw [u] at a <;> first | rfl | contradiction

private theorem residual_sat (r : Line) (f : Row n) :
    residual r f=false ↔ Satisfied r f := by
  unfold residual Satisfied
  cases dot f n (Nat.le_refl _) r.bits <;> cases r.rhs <;> decide

private theorem sameResidual (r s : Line) (f : Row n) (g : Row m)
    (e : Satisfied r f ↔ Satisfied s g) : residual r f=residual s g := by
  have w := ((residual_sat r f).trans e).trans (residual_sat s g).symm
  revert w
  cases residual r f <;> cases residual s g <;> decide

private theorem transport (xs : List (Claim n)) (q : Claim n → Claim m)
    (f : Row n) (g : Row m) (bs : List Bool)
    (agree : ∀ t,t∈xs → (Satisfied (pack t) f ↔ Satisfied (pack (q t)) g)) :
    (syndrome xs bs).bits.length=n ∧ (syndrome (xs.map q) bs).bits.length=m ∧
    residual (syndrome xs bs) f=residual (syndrome (xs.map q) bs) g := by
  have base : residual (blank n) f=residual (blank m) g := by
    unfold residual blank
    dsimp only
    rw [blank_dot,blank_dot]
  induction xs generalizing bs with
  | nil => exact ⟨zeros _,zeros _,base⟩
  | cons x xs ih =>
    cases bs with
    | nil => exact ⟨zeros _,zeros _,base⟩
    | cons a bs =>
      obtain ⟨l,r,e⟩ := ih bs (fun t u=>agree t (.tail _ u))
      cases a with
      | false => exact ⟨l,r,e⟩
      | true =>
        obtain ⟨v,j⟩ := combine_dot f _ (Nat.le_refl _) _ _ (line_size x) l
        obtain ⟨w,k⟩ := combine_dot g _ (Nat.le_refl _) _ _ (line_size (q x)) r
        refine ⟨v,w,?_⟩
        change residual (plus (pack x) (syndrome xs bs)) f=
          residual (plus (pack (q x)) (syndrome (xs.map q) bs)) g
        have t := sameResidual _ _ _ _ (agree x (.head _))
        unfold residual at e t ⊢
        dsimp only [plus]
        rw [j,k,mix _ _ (pack x).rhs _,mix _ _ (pack (q x)).rhs _,e,t]

variable (p : Fin m → Claim n) (a : Basis p m)
theorem project_residual (b : BinaryPanel p) (xs : List (Claim n)) (bin : Binary xs)
    (reads : Reads p xs) (bs : List Bool) (f : Row n) :
    (syndrome xs bs).bits.length=n ∧
    (syndrome (xs.map (projectClaim p a)) bs).bits.length=a.rank ∧
    residual (syndrome xs bs) f=residual (syndrome (xs.map (projectClaim p a)) bs) (encode p a f) := by
  apply transport
  intro t u
  apply (pack_ok t (bin _ u) f).trans
  apply Iff.trans _ (pack_ok _ rfl _).symm
  apply Iff.trans _ (project_holds p a t (bin _ u) _).symm
  have h := (agreement p b a f (sectionRow p a (encode p a f))).mp
    (fun i=>(section_ok p a _ i).symm)
  exact ⟨reads t u _ _ h,reads t u _ _ (fun i=>(h i).symm)⟩

private theorem lengthMap {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ e => exact congrArg Nat.succ e

theorem project_mask (b : BinaryPanel p) (xs : List (Claim n)) (bin : Binary xs)
    (reads : Reads p xs) (bs : List Bool) :
    checkMask n (xs.map pack) bs=checkMask a.rank ((xs.map (projectClaim p a)).map pack) bs := by
  have w := project_residual p a b xs bin reads bs
  let u := syndrome xs bs
  let v := syndrome (xs.map (projectClaim p a)) bs
  have eq : (∀ f : Row n,residual u f=true) ↔ ∀ g : Row a.rank,residual v g=true := by
    constructor
    · intro h g
      have q : residual v (encode p a (sectionRow p a g))=true :=
        (w (sectionRow p a g)).2.2.symm.trans (h _)
      unfold residual at q ⊢
      rw [congrDot _ g _ _ _ (fun i _=>section_ok p a g i)] at q
      exact q
    exact fun h f=>(w f).2.2.trans (h _)
  obtain ⟨s,t,_⟩ := w (fun _=>false)
  have r := ((clash_test u s).trans eq).trans (clash_test v t).symm
  unfold checkMask
  rw [lengthMap,lengthMap,lengthMap]
  cases l : decide (bs.length=xs.length) with
  | false => rfl
  | true =>
    change (u.rhs && decide (u.bits=List.replicate n false))=
      (v.rhs && decide (v.bits=List.replicate a.rank false))
    revert r
    cases (u.rhs && decide (u.bits=List.replicate n false)) <;>
      cases (v.rhs && decide (v.bits=List.replicate a.rank false)) <;> decide

theorem project_shortest (b : BinaryPanel p) (xs : List (Claim n)) (bin : Binary xs)
    (reads : Reads p xs) (bs : List Bool) :
    Shortest xs bs ↔ Shortest (xs.map (projectClaim p a)) bs := by
  have e := project_mask p a b xs bin reads
  exact ⟨fun h=>⟨(e _).symm.trans h.1,fun vs q=>h.2 vs ((e vs).trans q)⟩,
    fun h=>⟨(e _).trans h.1,fun vs q=>h.2 vs ((e vs).symm.trans q)⟩⟩

private def sample := basis examplePanel (by intro i;unfold examplePanel;split <;> rfl) 2 (Nat.le_refl _)
private def testMasks (bs : List Bool) :=
  let xs := [ab,bc,ac,ab]
  (checkMask 3 (xs.map pack) bs,
   checkMask sample.rank ((xs.map (projectClaim examplePanel sample)).map pack) bs)
#eval testMasks [true,true,true,true]
#eval testMasks [true,true,true,false]
#eval testMasks [false,true,true,true]
#eval testMasks [true,true,true]
#print axioms project_residual
#print axioms project_mask
#print axioms project_shortest
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel

