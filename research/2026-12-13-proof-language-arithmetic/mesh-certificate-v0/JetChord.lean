import JetAnalytic
import PrimitiveChord
import OrdinaryTag
set_option autoImplicit false
namespace JetFTC
open ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval verify sound Tree)
open PoleFixture (In)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
open MovingWindow (Near)
variable {a b x y z u v t : Value} {f : Form} {tree : Tree} {k j : Int}

def derivative (f : Form) (t v : Value) := rawSame (formal f t.d t.v) (v.v,v.d)
def inc (f : Form) (x y : Value) := add (eval f y) (neg (eval f x))
def chord (x y z : Value) : Raw := (z.v*(y.d*x.d),delta y x*z.d)

theorem graph (h : Safe a b f) (hx : In a b x) : ∃ v, derivative f x v :=
  ⟨⟨_,_,formal_nonzero h hx⟩,rfl⟩

theorem pass {A B C D : Raw} (s : sharp k A B) (e : rawSame A C) (r : rawSame B D)
    (p : C.2 ≠ 0) (q : D.2 ≠ 0) : sharp k C D := by
  unfold rawSame at *
  unfold sharp at *
  have t : C.2*D.2*(A.1*B.2-B.1*A.2) = A.2*B.2*(C.1*D.2-D.1*C.2) := by
    rw [Int.mul_sub,Int.mul_sub]
    congr 1
    · calc
        _ = A.1*C.2*(D.2*B.2) := by ac_rfl
        _ = _ := by rw [e];ac_rfl
    calc
      _ = B.1*D.2*(C.2*A.2) := by ac_rfl
      _ = _ := by rw [r];ac_rfl
  have w := Int.mul_lt_mul_of_pos_left s (norm_pos (Int.mul_ne_zero p q))
  rw [Int.mul_left_comm,←norm_mul,t,norm_mul (A.2*B.2),Int.mul_left_comm k,Int.mul_comm (absI (C.2*D.2))] at w
  exact Int.lt_of_mul_lt_mul_left w (nonneg _)

theorem aligned (h : Safe a b f) (hx : In a b x) (hy : In a b y) :
    rawSame (slope f x y) (chord x y (inc f x y)) := by
  let A := projective f x
  let B := projective f y
  let i := eval f x
  let j := eval f y
  have ex : A.1*i.d = i.v*A.2 := (compiler_exact h x hx).1
  have ey : B.1*j.d = j.v*B.2 := (compiler_exact h y hy).1
  change x.d*y.d*(B.1*A.2 - A.1*B.2)*(delta y x*(j.d*i.d)) =
    (j.v*i.d+(-i.v)*j.d)*(y.d*x.d)*(delta y x*A.2*B.2)
  rw [Int.neg_mul,←Int.sub_eq_add_neg]
  simp only [Int.mul_sub,Int.sub_mul]
  congr 1
  · calc
      _ = (B.1*j.d)*(x.d*y.d*A.2*delta y x*i.d) := by ac_rfl
      _ = _ := by rw [ey];ac_rfl
  calc
    _ = (A.1*i.d)*(x.d*y.d*B.2*delta y x*j.d) := by ac_rfl
    _ = _ := by rw [ex];ac_rfl

theorem flip (h : sharp k (slope f y x) (formal f y.d y.v)) :
    sharp k (slope f x y) (formal f y.d y.v) := by
  apply remove (A:=-1) (B:=1) h
  · dsimp only [slope,sec]
    rw [Int.neg_one_mul,Int.mul_comm y.d x.d,←Int.mul_neg,Int.neg_sub]
  · dsimp only [slope,sec]
    rw [Int.neg_one_mul,←Int.neg_mul,←Int.neg_mul,Int.neg_sub];ac_rfl
  · rw [Int.one_mul]
  rw [Int.one_mul]

#print axioms graph
#print axioms pass
#print axioms aligned
#print axioms flip
end JetFTC
