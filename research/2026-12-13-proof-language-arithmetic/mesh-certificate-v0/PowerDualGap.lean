import PowerDual
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts : List (Claim n)}

private theorem every {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p=true ↔ ∀ x,x∈xs → p x=true := by
  induction xs with
  | nil => exact ⟨fun _ _ h=>(nomatch h),fun _=>rfl⟩
  | cons x xs ih =>
    rw [List.all_cons]
    constructor
    · intro h y m
      have q : p x=true ∧ xs.all p=true := by
        cases a : p x <;> cases b : xs.all p <;> rw [a,b] at h <;> first | contradiction | exact ⟨rfl,rfl⟩
      cases m with
      | head => exact q.1
      | tail _ t => exact ih.mp q.2 _ t
    intro h
    rw [h _ (.head _),ih.mpr (fun y m=>h y (.tail _ m))]
    rfl

namespace Gap
def X : Wiring 3 := .tap ⟨0,by decide⟩ 1
def Y : Wiring 3 := .tap ⟨1,by decide⟩ 1
def Z : Wiring 3 := .tap ⟨2,by decide⟩ 1
def old := [pair X .blank 0,pair Y .blank 0,pair Z .blank 0,ab,bc,pair X Z 0]
def last := pair (.merge X Y) Z 1
def rows := last::old
def vec (a b c : Bool) : Row 3 := fun i=>match i.val with
  | 0 => a
  | 1 => b
  | _ => c
def normal (f : Row 3) := vec (f ⟨0,by decide⟩) (f ⟨1,by decide⟩) (f ⟨2,by decide⟩)

private theorem sameAnswer (t : Claim 3) (f : Row 3) :
    answer t f=true ↔ answer t (normal f)=true := by
  have e (w : Wiring 3) : value f w=value (normal f) w := by
    induction w with
    | blank => rfl
    | merge _ _ h i => rw [value,value,h,i]
    | tap i _ =>
      obtain ⟨i,h⟩ := i
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ i => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))
  apply (answer_ok ..).trans
  apply Iff.trans _ (answer_ok ..).symm
  unfold Holds
  rw [e,e]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bits (a b c d e f : Bool)
    (p : answer last (vec a b c)=true) (q : answer last (vec d e f)=true) :
    old.all (fun t=>answer t (vec a b c) || answer t (vec d e f))=false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first | rfl | contradiction

private theorem noPair (f g : Row 3) (p : answer last f=true) (q : answer last g=true)
    (h : ∀ t,t∈old → answer t f=true ∨ answer t g=true) : False := by
  have s := bits _ _ _ _ _ _ ((sameAnswer ..).mp p) ((sameAnswer ..).mp q)
  have d : old.all (fun t=>answer t (normal f) || answer t (normal g))=true := by
    apply (every ..).mpr
    intro t m
    cases h t m with
    | inl a => rw [(sameAnswer ..).mp a];rfl
    | inr a => rw [(sameAnswer ..).mp a];cases answer t (normal f) <;> rfl
  exact Bool.false_ne_true (s.symm.trans d)

private theorem pairwise (t : Claim 3) (f g h : Row 3) (fs : List (Row 3))
    (p : spare t (f::g::h::fs)=true) :
    (answer t f=true ∨ answer t g=true) ∧ (answer t f=true ∨ answer t h=true) ∧
      (answer t g=true ∨ answer t h=true) := by
  rw [spare] at p
  split at p
  · next a =>
      refine ⟨.inl a,.inl a,?_⟩
      rw [spare] at p
      split at p
      · next b => exact .inl b
      exact .inr ((every ..).mp p _ (.head _))
  have u := (every ..).mp p
  exact ⟨.inr (u _ (.head _)),.inr (u _ (.tail _ (.head _))),.inl (u _ (.head _))⟩

theorem gap_upper (fs : List (Row 3)) (d : disjointTests rows fs=true) : fs.length≤2 := by
  match fs with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_succ _
  | [_,_] => exact Nat.le_refl _
  | f::g::h::tail =>
    have p (t) (m : t∈rows) := pairwise t f g h tail ((every ..).mp d t m)
    obtain ⟨a,b,c⟩ := p last (.head _)
    cases a with
    | inl af =>
      cases c with
      | inl ag => exact False.elim (noPair f g af ag (fun t m=>(p t (.tail _ m)).1))
      | inr ah => exact False.elim (noPair f h af ah (fun t m=>(p t (.tail _ m)).2.1))
    | inr ag =>
      cases b with
      | inl af => exact False.elim (noPair f g af ag (fun t m=>(p t (.tail _ m)).1))
      | inr ah => exact False.elim (noPair g h ag ah (fun t m=>(p t (.tail _ m)).2.2))

def mask3 := [true,false,false,true,true,false,false]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem gap_exact :
    ticket last old (vec false false false) mask3=true ∧ Shortest rows mask3 ∧ weight mask3=3 ∧
    disjointTests rows [vec false false false, vec true false false]=true := by
  have q : lookupS rows (pack (clash 3))=some mask3 := by rfl
  have u := ((lookup_spec ..).2 _ q).2.2
  exact ⟨rfl,⟨rfl,fun vs h=>u _ (clash_derived vs h).1 (clash_derived vs h).2⟩,rfl,rfl⟩

#print axioms gap_exact
#print axioms gap_upper
#eval lookupS rows (pack (clash 3))
#eval disjointTests rows [vec false false false, vec true false false]
end Gap
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

