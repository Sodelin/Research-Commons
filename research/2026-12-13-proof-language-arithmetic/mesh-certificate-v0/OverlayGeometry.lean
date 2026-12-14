import Lean
import PairArithmetic
set_option autoImplicit false
namespace OverlayGeometry

def clip (a b t : Int) : Int := if t<a then a else if b<t then b else t
def overlap (a b x y : Int) : Int :=
  let upper := if b<y then b else y;
  let lower := if x<a then a else x;
  if upper<lower then 0 else upper-lower

open PairArithmetic

private theorem refl (x : Int) : x≤x :=
  Eq.mpr (congrArg Int.NonNeg (diag x)) (Int.NonNeg.mk 0)

private theorem trans {a b c : Int} (p : a≤b) (q : b≤c) : a≤c := by
  obtain ⟨k,h⟩ := Int.le.dest_sub p
  obtain ⟨l,g⟩ := Int.le.dest_sub q
  change Int.NonNeg (c-a)
  rw [←close a b c,h,g]
  exact Int.NonNeg.mk (k+l)

private theorem weak {x y : Int} (p : x < y) : x ≤ y := by
  apply trans (b:=x+1) _ p
  change Int.NonNeg (x+1-x)
  rw [comm x, Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk 1

private theorem diff (x y : Int) : -(y-x)=x-y := by
  rw [Int.sub_eq_add_neg,flipSum,Int.neg_neg,comm]
  rfl

private theorem gap (x y : Int) : x<y ↔ Int.NonNeg (y-x-1) := by
  change Int.NonNeg (y-(x+1)) ↔ _
  rw [Int.sub_eq_add_neg,flipSum,←asc]
  exact Iff.rfl

private theorem noLt {x y : Int} (p : x ≤ y) : ¬ y<x := by
  intro q
  have h := (gap y x).mp q
  obtain ⟨n,e⟩ := Int.le.dest_sub p
  rw [←diff x y, e, Int.sub_eq_add_neg, ←flipSum] at h
  change Int.NonNeg (Int.negSucc n) at h
  cases h

private theorem order {x y : Int} (p : ¬ y<x) : x≤y := by
  change Int.NonNeg (y-x)
  cases e : y-x with
  | ofNat n => exact Int.NonNeg.mk n
  | negSucc n =>
    apply False.elim
    apply p
    apply (gap y x).mpr
    rw [←diff x y, e]
    change Int.NonNeg (Int.ofNat n+1-1)
    rw [comm (Int.ofNat n),Int.sub_eq_add_neg,asc,comm (Int.ofNat n),←asc,inverse,comm 0,Int.add_zero]
    exact Int.NonNeg.mk _

private theorem anti {x y : Int} (p : x≤y) (q : y≤x) : x=y := by
  obtain ⟨k,a⟩ := Int.le.dest_sub p
  obtain ⟨l,b⟩ := Int.le.dest_sub q
  have c := close x y x
  rw [a,b,diag] at c
  have d : k+l=0 := Int.ofNat.inj c
  have f : k=0 := Nat.eq_zero_of_le_zero (d ▸ (Nat.le_add_right k l))
  rw [f] at a
  have g := congrArg (fun t : Int => t+x) a
  dsimp only at g
  rw [Int.sub_eq_add_neg,asc,comm (-x),inverse,Int.add_zero,comm (↑(0:Nat))] at g
  change y=x+0 at g
  rw [Int.add_zero] at g
  exact g.symm

private theorem left {a b t : Int} (ab : a≤b) (p : t≤a) : clip a b t=a := by
  unfold clip
  rw [if_neg (noLt (trans p ab))]
  by_cases h : t<a
  · exact if_pos h
  · rw [if_neg h]
    exact anti p (order h)

private theorem right {a b t : Int} (ab : a≤b) (p : b≤t) : clip a b t=b := by
  unfold clip
  rw [if_neg (noLt (trans ab p))]
  by_cases h : b<t
  · exact if_pos h
  · rw [if_neg h]
    exact anti (order h) p

theorem projected (a b x y : Int) (ab : a≤b) (xy : x≤y) :
    overlap a b x y = clip a b y - clip a b x := by
  unfold overlap
  dsimp only
  by_cases ya : y<a
  · rw [left ab (weak ya),left ab (trans xy (weak ya)), diag, if_neg (noLt (trans (weak ya) ab))]
    have xa : x<a := trans (orderJoin xy (refl 1)) ya
    rw [if_pos xa,if_pos ya]
  by_cases bx : b<x
  · rw [right ab (weak bx),right ab (trans (weak bx) xy),diag,if_neg (noLt (trans ab (weak bx)))]
    have by' : b<y := trans (show b+1 ≤ x from bx) xy
    rw [if_pos by',if_pos bx]
  unfold clip
  rw [if_neg ya, if_neg bx]
  apply if_neg
  apply noLt
  split <;> split
  · exact ab
  · exact order ya
  · exact order bx
  · exact xy

private theorem truncated (a b : Int) : 0 ≤ (if b<a then 0 else b-a) := by
  split
  · exact refl _
  next h =>
    have p := order h
    change Int.NonNeg (_-0)
    rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
    exact p

theorem nonnegative (a b x y : Int) : 0≤overlap a b x y := truncated _ _

private theorem loSwap (x y : Int) : (if x<y then x else y)=(if y<x then y else x) := by
  by_cases h : x<y
  · rw [if_pos h,if_neg (noLt (weak h))]
  by_cases k : y<x
  · rw [if_pos k,if_neg h]
  rw [if_neg h,if_neg k]
  exact anti (order h) (order k)

private theorem hiSwap (x y : Int) : (if x<y then y else x)=(if y<x then x else y) := by
  by_cases h : x<y
  · rw [if_pos h,if_neg (noLt (weak h))]
  by_cases k : y<x
  · rw [if_pos k,if_neg h]
  rw [if_neg h,if_neg k]
  exact anti (order k) (order h)

theorem swap (a b x y : Int) :
    overlap a b x y=overlap x y a b := by
  unfold overlap
  dsimp only
  rw [hiSwap x a,loSwap b y]

def roll (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => roll f n+f n

theorem cell_mass (a b : Int) (t : Nat → Int) (n : Nat)
    (ab : a≤b) (mono : ∀ i, i<n → t i≤t (i+1)) :
    roll (fun i => overlap a b (t i) (t (i+1))) n =
      clip a b (t n)-clip a b (t 0) := by
  induction n with
  | zero => exact (diag _).symm
  | succ n ih =>
    rw [roll, ih (fun i hi => mono i (Nat.lt_trans hi (Nat.lt_succ_self _))), projected a b _ _ ab (mono n (Nat.lt_succ_self _))]
    exact close _ _ _

-- The covering grid need not contain either endpoint of this cell.
theorem covered_cell (a b : Int) (t : Nat → Int) (n : Nat)
    (ab : a≤b) (left : t 0≤a) (right : b≤t n)
    (mono : ∀ i, i<n → t i≤t (i+1)) :
    roll (fun i => overlap a b (t i) (t (i+1))) n=b-a := by
  rw [cell_mass a b t n ab mono]
  rw [OverlayGeometry.left ab left, OverlayGeometry.right ab right]

structure Grid (start finish : Int) where
  last : Nat
  node : Nat → Int
  first : node 0=start
  final : node last=finish
  ordered : ∀ i, i<last → node i≤node (i+1)

private theorem monotonic {a b : Int} (g : Grid a b) {i j : Nat}
    (ij : i≤j) (hj : j≤g.last) : g.node i≤g.node j := by
  induction ij with
  | refl => exact refl _
  | @step j h ih =>
    exact trans (ih (Nat.le_of_succ_le hj)) (g.ordered j hj)

def mass {a b : Int} (p q : Grid a b) (i j : Nat) : Int :=
  overlap (p.node i) (p.node (i+1)) (q.node j) (q.node (j+1))

theorem row {a b : Int} (p q : Grid a b) (i : Nat) (hi : i<p.last) :
    roll (mass p q i) q.last=p.node (i+1)-p.node i := by
  apply covered_cell _ _ _ _ (p.ordered _ hi)
  · have h := monotonic p (Nat.zero_le i) (Nat.le_of_lt hi)
    rw [p.first] at h
    rwa [q.first]
  · have h := monotonic p (Nat.succ_le_of_lt hi) (Nat.le_refl _)
    rw [p.final] at h
    rwa [q.final]
  · exact q.ordered

private theorem roll_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → f i=g i) : roll f n=roll g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roll,roll,ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _))),h n (Nat.lt_succ_self _)]

theorem column {a b : Int} (p q : Grid a b) (j : Nat) (hj : j<q.last) :
    roll (fun i => mass p q i j) p.last=q.node (j+1)-q.node j := by
  rw [←row q p j hj]
  exact roll_congr _ _ _ (fun _ _ => swap _ _ _ _)

-- A positive weight always has a point common to the two closed
-- cells. Zero weights (including boundary-only contact) need no point.
theorem positive_intersection {a b x y : Int}
    (h : 0<overlap a b x y) :
    ∃ z : Int, a≤z ∧ z≤b ∧ x≤z ∧ z≤y := by
  refine ⟨if x<a then a else x,?_⟩
  unfold overlap at h
  dsimp only at h
  have bound (u l : Int) (p : 0 < (if u<l then (0:Int) else u-l)) : l≤u := by
    by_cases t : u<l
    · rw [if_pos t] at p
      exact False.elim (noLt (refl _) p)
    · exact order t
  have p := bound _ _ h
  have l : a≤(if x<a then a else x) ∧ x≤(if x<a then a else x) := by
    split
    next t => exact ⟨refl _,weak t⟩
    next t => exact ⟨order t,refl _⟩
  have r : (if b<y then b else y)≤b ∧ (if b<y then b else y)≤y := by
    split
    next t => exact ⟨refl _,weak t⟩
    next t => exact ⟨order t,refl _⟩
  exact ⟨l.1,trans p r.1,l.2,trans p r.2⟩

theorem telescope (u : Nat → Int) (n : Nat) :
    roll (fun i => u (i+1)-u i) n=u n-u 0 := by
  induction n with
  | zero => exact (diag _).symm
  | succ n ih => rw [roll,ih];exact close _ _ _

theorem total {a b : Int} (p q : Grid a b) :
    roll (fun i => roll (mass p q i) q.last) p.last=b-a := by
  have h := roll_congr (fun i => roll (mass p q i) q.last)
    (fun i => p.node (i+1)-p.node i) p.last (row p q)
  rw [telescope,p.first,p.final] at h
  exact h

-- A pair of endpoints may be presented in either orientation.
-- This wrapper is for geometry only; it does not assign an integral sign.
def low (x y : Int) := if x≤y then x else y
def high (x y : Int) := if x≤y then y else x

private theorem low_reverse (x y : Int) : low x y=low y x := by
  unfold low
  by_cases p : x≤y
  · rw [if_pos p]
    by_cases q : y≤x
    · rw [if_pos q]
      exact anti p q
    · rw [if_neg q]
  have q : y≤x := order (fun t => p (weak t))
  rw [if_neg p,if_pos q]

private theorem high_reverse (x y : Int) : high x y=high y x := by
  unfold high
  by_cases p : x≤y
  · rw [if_pos p]
    by_cases q : y≤x
    · rw [if_pos q]
      exact anti q p
    · rw [if_neg q]
  have q : y≤x := order (fun t => p (weak t))
  rw [if_neg p,if_pos q]

def unoriented (a b x y : Int) : Int :=
  overlap (low a b) (high a b) (low x y) (high x y)

theorem reverse_left (a b x y : Int) : unoriented a b x y=unoriented b a x y := by
  unfold unoriented
  rw [low_reverse a b,high_reverse a b]

theorem reverse_right (a b x y : Int) : unoriented a b x y=unoriented a b y x := by
  unfold unoriented
  rw [low_reverse x y,high_reverse x y]

#print axioms reverse_left
#print axioms reverse_right
#print axioms positive_intersection
#print axioms telescope
#print axioms cell_mass
#print axioms total
#print axioms row
#print axioms column
#print axioms projected
#print axioms nonnegative
#print axioms swap
#print axioms covered_cell
end OverlayGeometry
