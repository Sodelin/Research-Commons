import FiniteRootCardinality2235
set_option autoImplicit false
namespace CoefficientPole.PanelStockInvariant2345
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RelationalTail (Family)
open NamedGraph (Agree)
open NamedRootUniquenessInterface2225 (RootAt)
open PolynomialDecisionNamed2200 (NamedRoot)
open WindowSlope (le)
open FiniteRootCardinality2235 (Root Panel chooseFin)
open NamedRootPanel2235 (stock)

private def erase {m : Nat} (j v : Fin (m+1)) (H : v ≠ j) : Fin m :=
  ⟨if v.val < j.val then v.val else v.val-1, by
    have E : v.val ≠ j.val := fun e => H (Fin.ext e)
    have V := v.isLt
    have J := j.isLt
    split <;> omega⟩

private theorem eraseInjective {m : Nat} (j x y : Fin (m+1)) (X : x ≠ j) (Y : y ≠ j)
    (E : erase j x X = erase j y Y) : x=y := by
  apply Fin.ext
  have XE : x.val ≠ j.val := fun e => X (Fin.ext e)
  have YE : y.val ≠ j.val := fun e => Y (Fin.ext e)
  have H := congrArg Fin.val E
  change (if x.val < j.val then x.val else x.val-1) =
    (if y.val < j.val then y.val else y.val-1) at H
  split at H <;> split at H <;> omega

theorem finBound (n m : Nat) (f : Fin n → Fin m)
    (H : ∀ i j, f i=f j → i=j) : n≤m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact (f (Fin.last n)).elim0
    | succ m =>
      let last := f (Fin.last n)
      have avoid (i : Fin n) : f i.castSucc ≠ last := by
        intro E
        exact (Fin.ne_of_lt (Fin.castSucc_lt_last i)) (H _ _ E)
      let g (i : Fin n) := erase last (f i.castSucc) (avoid i)
      apply Nat.succ_le_succ
      apply ih m g
      intro i j E
      have L := congrArg (fun i : Fin (n+1) => i.val) (H _ _ (eraseInjective last _ _ _ _ E))
      exact Fin.ext L

theorem atMost {p : Row} {a b : Value} {n m : Nat} (P : Panel p a b n) (Q : Panel p a b m) :
    n≤m := by
  obtain ⟨f,F⟩ := chooseFin n (fun i j => Agree (P.rep i).val (Q.rep j).val)
    (fun i => Q.complete (P.rep i))
  apply finBound n m f
  intro i j E
  have J := F j
  rw [←E] at J
  exact P.distinct i j (NamedGraph.trans (Q.rep (f i)).property.1.1 (F i) ⟨J.2,J.1⟩)

theorem catalogStock {p : Row} {a b : Value} {n m : Nat} (P : Panel p a b n) (Q : Panel p a b m) :
    n=m := Nat.le_antisymm (atMost P Q) (atMost Q P)

theorem sameStock {p : Row} {a b : Value} (T S : NamedRootPanel2235.Panel p a b) :
    stock T=stock S := by
  obtain ⟨P⟩ := FiniteRootCardinality2235.fromTree T
  obtain ⟨Q⟩ := FiniteRootCardinality2235.fromTree S
  exact catalogStock P Q

/-- Reindex two catalogs in one parent window; no assumption about their
    geometry is needed beyond same-name promotion, disjointness, and coverage. -/
noncomputable def combine {p l r : Row} {a b c d e g : Value} {n m : Nat}
    (L : Panel l c d n) (R : Panel r e g m)
    (PL : ∀ X, RootAt l c d X → RootAt p a b X)
    (PR : ∀ X, RootAt r e g X → RootAt p a b X)
    (D : ∀ X Y, RootAt l c d X → RootAt r e g Y → ¬ Agree X Y)
    (C : ∀ X, RootAt p a b X → RootAt l c d X ∨ RootAt r e g X) :
    Panel p a b (n+m) := by
  let left (i : Fin n) : Root p a b := ⟨(L.rep i).val, PL _ (L.rep i).property⟩
  let right (j : Fin m) : Root p a b := ⟨(R.rep j).val, PR _ (R.rep j).property⟩
  let rep : Fin (n+m) → Root p a b := Fin.addCases left right
  have E (i : Fin n) : rep (Fin.castAdd m i)=left i := Fin.addCases_left i
  have F (j : Fin m) : rep (Fin.natAdd n j)=right j := Fin.addCases_right j
  refine ⟨rep,?_,?_⟩
  · intro i j
    refine Fin.addCases (m := n) (n := m) (motive := fun i =>
      Agree (rep i).val (rep j).val → i=j) ?_ ?_ i
    · intro i
      refine Fin.addCases (m := n) (n := m) (motive := fun j =>
        Agree (rep (Fin.castAdd m i)).val (rep j).val → Fin.castAdd m i=j) ?_ ?_ j
      · intro j J
        rw [E,E] at J
        exact congrArg (Fin.castAdd m) (L.distinct i j J)
      · intro j J
        rw [E,F] at J
        exact False.elim (D _ _ (L.rep i).property (R.rep j).property J)
    · intro i
      refine Fin.addCases (m := n) (n := m) (motive := fun j =>
        Agree (rep (Fin.natAdd n i)).val (rep j).val → Fin.natAdd n i=j) ?_ ?_ j
      · intro j J
        rw [F,E] at J
        exact False.elim (D _ _ (L.rep j).property (R.rep i).property ⟨J.2,J.1⟩)
      · intro j J
        rw [F,F] at J
        exact congrArg (Fin.natAdd n) (R.distinct i j J)
  · intro X
    cases C X.val X.property with
    | inl J =>
      obtain ⟨i,I⟩ := L.complete ⟨X.val,J⟩
      refine ⟨Fin.castAdd m i,?_⟩
      rw [E]
      exact I
    | inr J =>
      obtain ⟨i,I⟩ := R.complete ⟨X.val,J⟩
      refine ⟨Fin.natAdd n i,?_⟩
      rw [F]
      exact I

theorem partitionStock {p l r : Row} {a b c d e g : Value}
    (T : NamedRootPanel2235.Panel p a b)
    (L : NamedRootPanel2235.Panel l c d) (R : NamedRootPanel2235.Panel r e g)
    (PL : ∀ X, RootAt l c d X → RootAt p a b X)
    (PR : ∀ X, RootAt r e g X → RootAt p a b X)
    (D : ∀ X Y, RootAt l c d X → RootAt r e g Y → ¬ Agree X Y)
    (C : ∀ X, RootAt p a b X → RootAt l c d X ∨ RootAt r e g X) :
    stock T=stock L+stock R := by
  obtain ⟨T'⟩ := FiniteRootCardinality2235.fromTree T
  obtain ⟨L'⟩ := FiniteRootCardinality2235.fromTree L
  obtain ⟨R'⟩ := FiniteRootCardinality2235.fromTree R
  exact catalogStock T' (combine L' R' PL PR D C)

theorem splitStock {p : Row} {a u v b : Value}
    (T : NamedRootPanel2235.Panel p a b) (L : NamedRootPanel2235.Panel p a u)
    (R : NamedRootPanel2235.Panel p v b) (AU : le a u) (UV : le u v) (VB : le v b)
    (U : (read p u).v ≠ 0) (V : (read p v).v ≠ 0) (G : ¬NamedRoot p u v) :
    stock T=stock L+stock R :=
  sameStock T (.split AU UV VB U V G L R)

#print axioms finBound
#print axioms sameStock
#print axioms combine
#print axioms partitionStock
#print axioms splitStock
end CoefficientPole.PanelStockInvariant2345
