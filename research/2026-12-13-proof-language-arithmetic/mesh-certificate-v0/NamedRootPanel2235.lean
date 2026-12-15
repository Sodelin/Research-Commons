import QuadraticRootCensus2230
import ZeroSeamAudit2235
set_option autoImplicit false
namespace CoefficientPole.NamedRootPanel2235
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open RelationalTail (Family)
open NamedRootUniquenessInterface2225 (RootAt Isolated)
open PolynomialDecisionNamed2200 (NamedRoot)
open NamedGraph (Agree)
open NamedContinuity (Center)

private theorem chain {x y z : Value} (A : le x y) (B : le y z) : le x z := by
  have A' := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt z.pos)
  have B' := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt x.pos)
  unfold le at *
  exact Int.le_of_mul_le_mul_right (show (x.v*z.d)*y.d ≤ (z.v*x.d)*y.d from
    Int.le_trans (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using A')
      (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using B')) y.pos

private theorem widenCenter {X : Family} {a b c d : Value} (A : le a c) (B : le d b)
    (H : Center c d X) : Center a b X := by
  refine ⟨H.1,H.2.1,?_,?_⟩
  · intro t T
    apply H.2.2.1
    unfold CutAudit.lt at *
    have U := Int.mul_lt_mul_of_pos_right T c.pos
    have V := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt t.pos)
    apply Int.lt_of_mul_lt_mul_right (a := a.d) _ (Int.le_of_lt a.pos)
    exact Int.lt_of_lt_of_le (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using U)
      (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using V)
  · intro t T
    apply H.2.2.2
    unfold CutAudit.lt at *
    have U := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt t.pos)
    have V := Int.mul_lt_mul_of_pos_right T d.pos
    apply Int.lt_of_mul_lt_mul_right (a := b.d) _ (Int.le_of_lt b.pos)
    exact Int.lt_of_le_of_lt (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using U)
      (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using V)


/-- The panel is proof data over the original row. Its recursion is on the finite
    certificate, not on the names or the polynomial degree. -/
inductive Panel (p : Row) : Value → Value → Type where
  | empty {a b} : le a b → (¬ NamedRoot p a b) → Panel p a b
  | isolated {a b} : le a b → Isolated p a b → Panel p a b
  | split {a u v b} : le a u → le u v → le v b →
      (read p u).v ≠ 0 → (read p v).v ≠ 0 → (¬ NamedRoot p u v) →
      Panel p a u → Panel p v b → Panel p a b

def windows {p : Row} {a b : Value} (T : Panel p a b) : List (Value × Value) :=
  match T with
  | .empty _ _ => []
  | .isolated _ _ => [(a,b)]
  | .split _ _ _ _ _ _ L R => windows L ++ windows R

def stock {p : Row} {a b : Value} (T : Panel p a b) : Nat :=
  match T with
  | .empty _ _ => 0
  | .isolated _ _ => 1
  | .split _ _ _ _ _ _ L R => stock L + stock R

theorem length {p : Row} {a b : Value} (T : Panel p a b) :
    (windows T).length = stock T := by
  induction T with
  | empty => rfl
  | isolated => rfl
  | split _ _ _ _ _ _ _ _ L R => simp only [windows,stock,List.length_append,L,R]

theorem allIsolated {p : Row} {a b : Value} (T : Panel p a b) :
    ∀ w ∈ windows T, Isolated p w.1 w.2 := by
  induction T with
  | empty => simp [windows]
  | isolated _ H =>
    intro w E
    have e := List.eq_of_mem_singleton E
    rw [e]
    exact H
  | split _ _ _ _ _ _ _ _ L R =>
    intro w E
    have W := List.mem_append.mp E
    exact W.elim (L w) (R w)

theorem covers {p : Row} {a b : Value} (T : Panel p a b) :
    ∀ X, RootAt p a b X → ∃ w ∈ windows T, RootAt p w.1 w.2 X := by
  induction T with
  | empty _ N =>
    intro X H
    exact False.elim (N ⟨X,H.1,H.2⟩)
  | isolated _ _ =>
    intro X H
    exact ⟨_,List.mem_cons_self,H⟩
  | @split a u v b AU UV VB U V N l r L R =>
    intro X H
    rcases QuadraticRootCensus2230.splitRoot p a u v b AU UV VB U V N X H with H | H
    · obtain ⟨w,W,E⟩ := L X H
      exact ⟨w,List.mem_append_left _ W,E⟩
    · obtain ⟨w,W,E⟩ := R X H
      exact ⟨w,List.mem_append_right _ W,E⟩

theorem reportsRoot {p : Row} {a b : Value} (T : Panel p a b) :
    ∀ X, RootAt p a b X →
      ∃ w ∈ windows T, ∃ Y, RootAt p w.1 w.2 Y ∧ Agree Y X := by
  intro X H
  obtain ⟨w,W,E⟩ := covers T X H
  obtain ⟨Y,R,U⟩ := allIsolated T w W
  exact ⟨w,W,Y,R,U X E⟩

theorem ordered {p : Row} {a b : Value} (T : Panel p a b) : le a b :=
  match T with
  | .empty H _ | .isolated H _ => H
  | .split A M B _ _ _ _ _ => chain A (chain M B)

theorem windowBounds {p : Row} {a b : Value} (T : Panel p a b) :
    ∀ w ∈ windows T, le a w.1 ∧ le w.1 w.2 ∧ le w.2 b := by
  induction T with
  | empty => simp [windows]
  | @isolated a b H _ =>
    intro w E
    have e := List.eq_of_mem_singleton E
    subst w
    exact ⟨Int.le_refl _,H,Int.le_refl _⟩
  | split AU UV VB _ _ _ _ _ L R =>
    intro w E
    rcases List.mem_append.mp E with M|M
    · have Q := L w M
      exact ⟨Q.1,Q.2.1,chain Q.2.2 (chain UV VB)⟩
    · have Q := R w M
      exact ⟨chain (chain AU UV) Q.1,Q.2.1,Q.2.2⟩

theorem liftWindow {p : Row} {a b : Value} (T : Panel p a b) {w : Value × Value}
    (M : w ∈ windows T) {X : Family} (H : RootAt p w.1 w.2 X) : RootAt p a b X := by
  have B := windowBounds T w M
  exact (NamedRootWindow2230.root_iff p a b w.1 w.2 X
    (fun _ I => ⟨chain B.1 I.1,chain I.2 B.2.2⟩) (ordered T) B.2.1
      (widenCenter B.1 B.2.2 H.1) H.1).mpr H

theorem classify {p : Row} {a b : Value} (T : Panel p a b) (X : Family) :
    RootAt p a b X ↔ ∃ w ∈ windows T, RootAt p w.1 w.2 X :=
  ⟨covers T X,fun ⟨_,M,H⟩ => liftWindow T M H⟩

theorem sidesDistinct {p : Row} {a u v b : Value} {X Y : Family}
    (AU : le a u) (UV : le u v) (VB : le v b) (U : (read p u).v ≠ 0)
    (L : RootAt p a u X) (R : RootAt p v b Y) : ¬ Agree X Y := by
  intro E
  have CY := widenCenter (c:=v) (d:=b) UV (Int.le_refl _) R.1
  have CX : Center u b X := ⟨L.1.1,L.1.2.1,
    fun t T => RelationalTail.lower_transfer CY.1 E.2 (CY.2.2.1 t T),
    (widenCenter (c:=a) (d:=u) (Int.le_refl _) (chain UV VB) L.1).2.2.2⟩
  have S := ZeroSeamAudit2235.adjacentAgree L.1 CX
  exact U (QuadraticIrrationalAudit2230.rational_read_of_root p a u u X
    ⟨AU,Int.le_refl _⟩ S L.2)

def Distinct (p : Row) (w z : Value × Value) : Prop :=
  ∀ X Y, RootAt p w.1 w.2 X → RootAt p z.1 z.2 Y → ¬ Agree X Y

theorem pairwiseDistinct {p : Row} {a b : Value} (T : Panel p a b) :
    (windows T).Pairwise (Distinct p) := by
  induction T with
  | empty => exact .nil
  | isolated => exact .cons (by simp) .nil
  | split AU UV VB U _ _ l r L R =>
    apply List.pairwise_append.mpr
    refine ⟨L,R,?_⟩
    intro w W z Z X Y Xr Yr
    exact sidesDistinct AU UV VB U (liftWindow l W Xr) (liftWindow r Z Yr)

theorem zeroCount {p : Row} {a b : Value} (T : Panel p a b) :
    stock T = 0 ↔ ¬ NamedRoot p a b := by
  constructor
  · intro E
    have Len := E
    rw [← length T] at Len
    have Empty := List.length_eq_zero_iff.mp Len
    rintro ⟨X,C,Z⟩
    obtain ⟨w,W,_⟩ := covers T X ⟨C,Z⟩
    rw [Empty] at W
    exact List.not_mem_nil W
  · intro N
    rw [← length T]
    apply List.length_eq_zero_iff.mpr
    cases E : windows T with
    | nil => rfl
    | cons w ws =>
      have W : w ∈ windows T := by rw [E]; exact List.mem_cons_self
      obtain ⟨X,R,_⟩ := allIsolated T w W
      have H := liftWindow T W R
      exact False.elim (N ⟨X,H.1,H.2⟩)

#print axioms zeroCount
#print axioms pairwiseDistinct
#print axioms classify
#print axioms length
#print axioms allIsolated
#print axioms covers
#print axioms reportsRoot
end CoefficientPole.NamedRootPanel2235
