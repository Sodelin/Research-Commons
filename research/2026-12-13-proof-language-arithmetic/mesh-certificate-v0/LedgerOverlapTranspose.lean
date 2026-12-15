import LedgerDiagnosisAlias
set_option autoImplicit false
namespace LedgerOverlapTranspose
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open ArbitraryTag (Table)
open LedgerCrossLayoutCheck (rawMass sameExtent extent_iff pair check check_iff)
open LedgerOverlapWitness (Report witness diagnose returned)
open SignedOrderCore PairArithmetic

variable {G H : Value → Value → Prop} {p q : Native}

theorem mass_swap (p q : Native) (i j : Nat) : rawMass p q i j=rawMass q p j i :=
  OverlayGeometry.swap _ _ _ _

private theorem not_reverse {a b : Int} (h : a<b) : ¬b<a := noLt (weak h)

private theorem strictWeak {a b c : Int} (h : a<b) (l : b≤c) : a<c := by
  by_cases z : a<c
  · exact z
  exact False.elim (noLt (tri l (order z)) h)

private theorem node_order (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)

/-- Positive entries of the overlap matrix cannot cross in index order.
    This works with repeated grid vertices and unequal layout lengths. -/
theorem ordered_pairs {i j k l : Nat} (ik : i<k) (kp : k<p.last) (jq : j<q.last)
    (x : 0<rawMass p q i j) (y : 0<rawMass p q k l) : j≤l := by
  apply Nat.le_of_not_gt
  intro lj
  have X := WindowGeometry.left_witness x
  have Y := WindowGeometry.left_witness y
  have pp := rightScale q.stockPos (node_order p (Nat.succ_le_of_lt ik) (Nat.le_of_lt kp))
  have qq := rightScale p.stockPos (node_order q (Nat.succ_le_of_lt lj) (Nat.le_of_lt jq))
  exact not_reverse (strictWeak X.2.1 (tri pp Y.1))
    (strictWeak Y.2.2.2 (tri qq X.2.2.1))

private theorem Bool_ext {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Bool.noConfusion (h.mpr rfl))
  · exact False.elim (Bool.noConfusion (h.mp rfl))
  rfl

theorem pair_swap (A : Table G p) (B : Table H q) (i j : Nat) :
    pair A B i j=pair B A j i := by
  unfold pair
  rw [mass_swap p q i j]
  split
  · apply Bool_ext
    exact ⟨fun h=>decide_eq_true (of_decide_eq_true h : A.val i*B.S=B.val j*A.S).symm,
      fun h=>decide_eq_true (of_decide_eq_true h : B.val j*A.S=A.val i*B.S).symm⟩
  rfl

private theorem bad (A : Table G p) (B : Table H q) {i j : Nat}
    (o : 0<rawMass p q i j) (neq : A.val i*B.S≠B.val j*A.S) : ¬pair A B i j=true := by
  unfold pair
  rw [if_pos o]
  exact fun h=>neq (of_decide_eq_true h)

theorem reports_transpose {A : Table G p} {B : Table H q}
    (r : Report A B) (s : Report B A) {i j k l : Nat}
    (u : witness r=some (i,j)) (v : witness s=some (k,l)) :
    k=j ∧ l=i := by
  obtain ⟨_,hi,hj,x,a,row,cell⟩ := returned r i j u
  obtain ⟨_,hk,hl,y,b,row',cell'⟩ := returned s k l v
  have yy : 0<rawMass p q l k := (mass_swap p q l k).symm ▸ y
  have badA := bad A B x a
  have badB := bad B A y b
  have il : i=l := by
    cases Nat.lt_trichotomy i l with
    | inl e =>
      cases Nat.eq_or_lt_of_le (ordered_pairs e hl hj x yy) with
      | inl f =>
        exact False.elim (badA ((pair_swap B A j i) ▸ (f.symm ▸ cell' i e)))
      | inr f =>
        exact False.elim (badA ((pair_swap B A j i) ▸ row' j f i hi))
    | inr e =>
      cases e with
      | inl f => exact f
      | inr f =>
        exact False.elim (badB ((pair_swap A B l k) ▸ row l f k hk))
  subst l
  refine ⟨?_,rfl⟩
  cases Nat.lt_trichotomy k j with
  | inl e =>
    exact False.elim (badB ((pair_swap A B i k) ▸ cell k e))
  | inr e =>
    cases e with
    | inl f => exact f
    | inr f =>
      exact False.elim (badA ((pair_swap B A j i) ▸ row' j f i hi))

private theorem swapping_has_bad {A : Table G p} {B : Table H q}
    (r : Report A B) (s : Report B A) {i j : Nat} (h : witness r=some (i,j)) :
    ∃ k l, witness s=some (k,l) := by
  obtain ⟨g,hi,hj,over,neq,_,_⟩ := returned r i j h
  cases s with
  | accepted proof =>
    obtain ⟨extent,good⟩ := (check_iff B A).mp proof
    have over' : 0<rawMass q p j i := mass_swap p q i j ▸ over
    exact False.elim (neq (good j hj i hi over').symm)
  | extentMismatch proof =>
    have yes : sameExtent q p=true := extent_iff.mpr ⟨g.1.symm,g.2.symm⟩
    exact False.elim (Bool.noConfusion (proof.symm.trans yes))
  | firstMismatch _ k l _ _ _ _ _ _ =>
    exact ⟨k,l,rfl⟩

theorem diagnose_transpose (A : Table G p) (B : Table H q) :
    witness (diagnose B A) = (witness (diagnose A B)).map Prod.swap := by
  let r := diagnose A B
  let s := diagnose B A
  change witness s=(witness r).map Prod.swap
  cases h : witness r with
  | none =>
    cases e : witness s with
    | none => rfl
    | some z =>
      obtain ⟨i,j⟩ := z
      obtain ⟨k,l,w⟩ := swapping_has_bad s r e
      exact False.elim (Option.noConfusion (h.symm.trans w))
  | some z =>
    obtain ⟨i,j⟩ := z
    obtain ⟨k,l,e⟩ := swapping_has_bad r s h
    obtain ⟨a,b⟩ := reports_transpose r s h e
    rw [e,a,b]
    rfl

#print axioms diagnose_transpose
#print axioms mass_swap
#print axioms ordered_pairs
#print axioms pair_swap
#print axioms reports_transpose
end LedgerOverlapTranspose
