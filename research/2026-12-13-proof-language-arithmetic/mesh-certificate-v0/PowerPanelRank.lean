import PowerProbePanel
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel
variable {n m : Nat}

def linearPart (t : Claim n) (f : Row n) := dot f n (Nat.le_refl _) (pack t).bits
private def addRow (f g : Row n) : Row n := fun i=>Bool.xor (f i) (g i)

private theorem linearXor (t : Claim n) (f g : Row n) :
    linearPart t (addRow f g)=Bool.xor (linearPart t f) (linearPart t g) := by
  have aux (k : Nat) (h : k≤n) (bs : List Bool) :
      dot (addRow f g) k h bs=Bool.xor (dot f k h bs) (dot g k h bs) := by
    induction k generalizing bs with
    | zero => rfl
    | succ k ih =>
      cases bs with
      | nil => rfl
      | cons a bs =>
        rw [dot,dot,dot,ih]
        unfold addRow
        cases dot f k (Nat.le_of_lt h) bs <;> cases dot g k (Nat.le_of_lt h) bs <;>
          cases f ⟨k,h⟩ <;> cases g ⟨k,h⟩ <;> cases a <;> rfl
  exact aux _ _ _

private def ask (t : Claim n) (b : Bool) : Claim n :=
  {t with left := 0, right := if b then 1 else 0}

private theorem ask_ok (t : Claim n) (d : t.row.d=2) (b : Bool) (f : Row n) :
    Holds (ask t b) f ↔ linearPart t f=b := by
  apply (pack_ok (ask t b) d f).symm.trans
  cases b <;> exact Iff.rfl

variable (p : Fin m → Claim n)

private def zeroes : (k : Nat) → k≤m → List (Claim n)
  | 0,_ => []
  | k+1,l => ask (p ⟨k,l⟩) false :: zeroes k (Nat.le_of_lt l)

private def SameTo (k : Nat) (f g : Row n) :=
  ∀ i : Fin m,i.val<k → linearPart (p i) f=linearPart (p i) g

private theorem zeroes_ok (b : BinaryPanel p) (k : Nat) (h : k≤m) :
    Binary (zeroes p k h) ∧ ∀ f,Fits (zeroes p k h) f ↔
      ∀ i : Fin m,i.val<k → linearPart (p i) f=false := by
  induction k with
  | zero => exact ⟨fun _ a=>(nomatch a),fun _=>⟨fun _ _ l=>False.elim (Nat.not_lt_zero _ l),
      fun _ _ u=>nomatch u⟩⟩
  | succ k ih =>
    obtain ⟨u,r⟩ := ih (Nat.le_of_lt h)
    rw [zeroes]
    constructor
    · intro _ l
      cases l with
      | head => exact b _
      | tail _ w => exact u _ w
    intro f
    constructor
    · intro a i t
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with
      | inl q => exact (r f).mp (fun _ j=>a _ (.tail _ j)) i q
      | inr q =>
        obtain ⟨i,w⟩ := i
        change i=k at q
        subst i
        exact (ask_ok _ (b _) _ _).mp (a _ (.head _))
    intro a t z
    cases z with
    | head => exact (ask_ok _ (b _) _ _).mpr (a ⟨k,h⟩ (Nat.lt_succ_self _))
    | tail _ j => exact (r f).mpr (fun i l=>a i (Nat.lt_succ_of_lt l)) _ j

structure Basis (k : Nat) where
  rank : Nat
  idx : Fin rank → Fin m
  lift : Row rank → Row n
  span : ∀ f g,(∀ i,linearPart (p (idx i)) f=linearPart (p (idx i)) g) ↔ SameTo p k f g
  onto : ∀ a i,linearPart (p (idx i)) (lift a)=a i

private def extendIdx {r : Nat} (j : Fin m) (q : Fin r → Fin m) : Fin (r+1) → Fin m
  | ⟨0,_⟩ => j
  | ⟨i+1,l⟩ => q ⟨i,Nat.lt_of_succ_lt_succ l⟩

private def adjust (x : Claim n) (w f : Row n) (target : Bool) :=
  if linearPart x f=target then f else addRow f w

private theorem adjust_ok (x : Claim n) (w f : Row n) (target : Bool)
    (h : linearPart x w=true) : linearPart x (adjust x w f target)=target := by
  unfold adjust
  split
  · assumption
  next t =>
    rw [linearXor,h]
    cases a : linearPart x f <;> cases target <;> rw [a] at t <;> first | rfl | contradiction

private theorem adjust_keep (x y : Claim n) (w f : Row n) (target : Bool)
    (h : linearPart y w=false) : linearPart y (adjust x w f target)=linearPart y f := by
  unfold adjust
  split
  · rfl
  rw [linearXor,h]
  cases linearPart y f <;> rfl

private def step (b : BinaryPanel p) (k : Nat) (l : k<m) (old : Basis p k) :
    Basis p (k+1) := by
  let j : Fin m := ⟨k,l⟩
  let x := p j
  let zs := zeroes p k (Nat.le_of_lt l)
  have z := zeroes_ok p b k (Nat.le_of_lt l)
  let xs := ask x true :: zs
  have bin : Binary xs := by
    intro _ u
    unfold xs at u
    cases u with
    | head => exact b j
    | tail _ a => exact z.1 _ a
  cases e : decideSource xs bin with
  | inr bs =>
    refine ⟨old.rank,old.idx,old.lift,?_,old.onto⟩
    intro f g
    apply (old.span f g).trans
    constructor
    · intro a i t
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with
      | inl q => exact a i q
      | inr q =>
        obtain ⟨i,w⟩ := i
        change i=k at q
        subst i
        change linearPart x f=linearPart x g
        by_cases r : linearPart x f=linearPart x g
        · exact r
        apply False.elim (check_sound _ bin _ bs.property (addRow f g) ?_)
        intro _ u
        unfold xs at u
        cases u with
        | head =>
          apply (ask_ok x (b j) _ _).mpr
          rw [linearXor]
          cases v : linearPart x f <;> cases h : linearPart x g <;>
            rw [v,h] at r <;> first | rfl | contradiction
        | tail _ y =>
          refine (z.2 _).mpr ?_ _ y
          intro i m
          rw [linearXor,a i m]
          cases linearPart (p i) g <;> rfl
    exact fun a i t=>a i (Nat.lt_succ_of_lt t)
  | inl w =>
    have fit := (branches xs bin).1 w e
    have t := (ask_ok x (b j) true w).mp (fit _ (.head _))
    have q := (z.2 w).mp (fun _ h=>fit _ (.tail _ h))
    let buildLift (a : Row (old.rank+1)) :=
      adjust x w (old.lift (fun i=>a i.succ)) (a ⟨0,Nat.zero_lt_succ _⟩)
    refine ⟨old.rank+1,extendIdx j old.idx,buildLift,?_,?_⟩
    · intro f g
      constructor
      · intro h i a
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with
        | inl m => exact (old.span f g).mp (fun i=>h i.succ) i m
        | inr m =>
          obtain ⟨i,u⟩ := i
          change i=k at m
          subst i
          exact h ⟨0,Nat.zero_lt_succ _⟩
      intro h i
      obtain ⟨i,u⟩ := i
      cases i with
      | zero => exact h j (Nat.lt_succ_self _)
      | succ i => exact (old.span f g).mpr (fun i m=>h i (Nat.lt_succ_of_lt m)) ⟨i,Nat.lt_of_succ_lt_succ u⟩
    intro a i
    obtain ⟨i,u⟩ := i
    cases i with
    | zero => exact adjust_ok x w _ _ t
    | succ i =>
      let d : Fin old.rank := ⟨i,Nat.lt_of_succ_lt_succ u⟩
      have h : linearPart (p (old.idx d)) w=false := by
        have null (y : Claim n) : linearPart y (fun _=>false)=false := by
          have aux (k : Nat) (l : k≤n) (bs : List Bool) : dot (fun _=>false) k l bs=false := by
            induction k generalizing bs with
            | zero => rfl
            | succ k ih => cases bs with
              | nil => rfl
              | cons a bs => rw [dot,ih];rfl
          exact aux _ _ _
        exact ((old.span w (fun _=>false)).mpr (fun i m=>(q i m).trans (null _).symm) d).trans (null _)
      exact (adjust_keep x _ w _ _ h).trans (old.onto (fun i=>a i.succ) d)

def basis (b : BinaryPanel p) : (k : Nat) → k≤m → Basis p k
  | 0,_ => ⟨0,fun i=>False.elim (Nat.not_lt_zero _ i.isLt),fun _ _=>false,
      fun _ _=>⟨fun _ _ h=>False.elim (Nat.not_lt_zero _ h),
        fun _ i=>False.elim (Nat.not_lt_zero _ i.isLt)⟩,fun _ i=>False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | k+1,l => step p b k l (basis b k (Nat.le_of_lt l))

private theorem answerLinear (t : Claim n) (d : t.row.d=2) (f g : Row n) :
    answer t f=answer t g ↔ linearPart t f=linearPart t g := by
  have h (u : Row n) : answer t u=true ↔ linearPart t u=(pack t).rhs :=
    (answer_ok ..).trans (pack_ok t d _).symm
  have a := h f
  have c := h g
  revert a c
  cases answer t f <;> cases answer t g <;> cases linearPart t f <;> cases linearPart t g <;>
    cases (pack t).rhs <;> decide

def encode (a : Basis p m) (f : Row n) : Row a.rank :=
  fun i=>linearPart (p (a.idx i)) f

theorem agreement (b : BinaryPanel p) (a : Basis p m) (f g : Row n) :
    (∀ i,encode p a f i=encode p a g i) ↔ ∀ j,view p f j=view p g j := by
  apply (a.span f g).trans
  exact ⟨fun h i=>(answerLinear _ (b i) f g).mpr (h i i.isLt),
    fun h i _=>(answerLinear _ (b i) f g).mp (h i)⟩

private theorem memMap {α β : Type} (f : α → β) {x : α} {xs : List α}
    (h : x∈xs) : f x∈xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem msize {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem basis_price (b : BinaryPanel p) (a : Basis p m) (k : Nat) :
    (∃ fs,Adequate p fs ∧ fs.length≤k) ↔ 2^a.rank≤k := by
  constructor
  · rintro ⟨fs,q,l⟩
    apply Nat.le_trans _ l
    rw [←msize (encode p a) fs]
    apply atlas_min
    intro z
    obtain ⟨g,u,h⟩ := (panel_exact p b fs).mp q (a.lift z)
    exact ⟨_,memMap (encode p a) u,fun i=>(a.onto z i).symm.trans ((agreement p b a _ _).mpr h i)⟩
  intro h
  refine ⟨liftAtlas a.lift,(panel_exact p b _).mpr ?_,?_⟩
  · intro f
    obtain ⟨z,u,e⟩ := (atlas_exact a.rank).1 (encode p a f)
    exact ⟨_,memMap a.lift u,(agreement p b a _ _).mp (fun i=>(e i).trans (a.onto z i).symm)⟩
  unfold liftAtlas
  rw [msize,(atlas_exact a.rank).2]
  exact h

#print axioms basis
#print axioms agreement
#print axioms basis_price
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel

