import TurnAvoid
import TurnRefine
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive)
open ChartChord (Site SameSite)
open RealTurn (Circle)
variable {P Q R S T : Site} {a b c d i j : Bool}

/-- A positive three-cycle cannot lie entirely on one strict side of
a reference diameter. This is the Plücker consequence in balance. -/
theorem mixed (s : Circle S) (p : Circle P) (q : Circle Q) (r : Circle R)
    (h : Positive P Q) (g : Positive Q R) (l : Positive R P)
    (x : Side S P i) (y : Side S Q i) (z : Side S R i) : False := by
  have t := balance s p q r h g x y z (d:=false) l
  cases i <;> exact (show (0:Int)≠1 from by decide) t

/-- For positively oriented reference rays S,T the region is the open sector
from S to T. Endpoints must avoid both reference diameters. -/
def region (a b : Bool) : Int := if a then if b then 0 else 1 else 0

theorem local_change (s : Circle S) (t : Circle T) (p : Circle P) (q : Circle Q)
    (st : Positive S T) (pq : Positive P Q)
    (x : Side S P a) (y : Side T P b) (z : Side S Q c) (w : Side T Q d) :
    carry a c - carry b d = region c d - region a b := by
  cases a <;> cases b <;> cases c <;> cases d <;> try rfl
  · exact False.elim (mixed p s t q st w z (i:=true) x y pq)
  · exact False.elim (mixed q s t p st y x (i:=false) z w pq)
  · exact False.elim (mixed t s p q x pq z (i:=false) st y w)
  exact False.elim (mixed s t p q y pq w (i:=true) st x z)

theorem change (s : Circle S) (t : Circle T) (p : Circle P) (q : Circle Q)
    (st : Positive S T) (pq : Side P Q i)
    (x : Side S P a) (y : Side T P b) (z : Side S Q c) (w : Side T Q d) :
    crossing i a c - crossing i b d = region c d - region a b := by
  cases i
  · change -carry c a - -carry d b = _
    have h := local_change s t q p st pq z w x y
    rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
    change carry d b - carry c a = _
    rw [←diff,h]
    exact diff _ _
  exact local_change s t p q st pq x y z w

abbrev SignRow := Nat → Bool
abbrev Vertices := Nat → Site
variable {n : Nat} {X : Vertices} {f g u v : SignRow}

def Route (n : Nat) (X : Vertices) (u : SignRow) :=
  (∀ j, j≤n → Circle (X j)) ∧ (∀ j, j<n → Side (X j) (X (j+1)) (u j))

def Transverse (n : Nat) (X : Vertices) (S : Site) (f : SignRow) :=
  Circle S ∧ ∀ j, j≤n → Side S (X j) (f j)

def flux (u f : SignRow) : Nat → Int
  | 0 => 0
  | n+1 => flux u f n + crossing (u n) (f n) (f (n+1))

theorem telescope (a : Route n X u) (s : Transverse n X S f) (t : Transverse n X T g)
    (e : Positive S T) :
    flux u f n - flux u g n = region (f n) (g n) - region (f 0) (g 0) := by
  induction n with
  | zero => rw [diag];rfl
  | succ n ih =>
    have l := Nat.le_succ n
    have r := Nat.le_refl (n+1)
    have h := ih ⟨fun i j => a.1 i (Nat.le_succ_of_le j),fun i j => a.2 i (Nat.lt_succ_of_lt j)⟩
      ⟨s.1,fun i j => s.2 i (Nat.le_succ_of_le j)⟩ ⟨t.1,fun i j => t.2 i (Nat.le_succ_of_le j)⟩
    have p := change s.1 t.1 (a.1 n l) (a.1 _ r) e (a.2 n r) (s.2 _ l) (t.2 _ l)
      (s.2 _ r) (t.2 _ r)
    rw [flux,flux,←subJoin,h,p,close]

theorem same_end (a : Route n X u) (s : Transverse n X S f)
    (z : SameSite (X 0) (X n)) : f 0=f n := by
  have e : SameSite S S := ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  exact exclusive s.1 (a.1 _ (Nat.le_refl _)) (move e z (s.2 _ (Nat.zero_le _))) (s.2 _ (Nat.le_refl _))

private theorem eq_of_zero {x y : Int} (e : x-y=0) : x=y := by
  have t := congrArg (fun u => u+y) e
  dsimp only at t
  rw [Int.sub_eq_add_neg,asc,comm (-y),inverse,Int.add_zero,comm 0,Int.add_zero] at t
  exact t

theorem close_change (a : Route n X u) (s : Transverse n X S f) (t : Transverse n X T g)
    (z : SameSite (X 0) (X n)) (e : Side S T i) : flux u f n = flux u g n := by
  cases i
  · have h := telescope a t s e
    rw [same_end a s z,same_end a t z,diag] at h
    exact (eq_of_zero h).symm
  have h := telescope a s t e
  rw [same_end a s z,same_end a t z,diag] at h
  exact eq_of_zero h

#print axioms mixed
#print axioms local_change
#print axioms change
#print axioms telescope
#print axioms same_end
#print axioms close_change
end TurnFlux
