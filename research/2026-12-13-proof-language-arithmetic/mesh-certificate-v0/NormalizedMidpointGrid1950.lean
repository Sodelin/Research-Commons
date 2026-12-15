import NormalizedGrid1950
set_option autoImplicit false
namespace NormalizedMidpointGrid
open ModulusZone (Value)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open GaugeBar (Child)
open RelationalTail (mid Sep)
open StepMesh (Grid)
open AdjacentSplice (Same)
variable {x y u v : Value}
private theorem halves (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

private def Wide (k w : Int) (x y : Value) :=
  w*(x.d*y.d) ≤ k*(y.v*x.d-x.v*y.d)

section Replay
variable {a b : Value}
private theorem cross (h : Same x a) (y b : Value) :
    x.v*y.d*(a.d*b.d) = a.v*b.d*(x.d*y.d) := by
  calc
    _ = x.v*a.d*(y.d*b.d) := by rw [slide,switch y.d a.d,←slide]
    _ = a.v*x.d*(y.d*b.d) := by rw [show x.v*a.d = a.v*x.d from h]
    _ = _ := by apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

private theorem cross' (h : Same y b) (x a : Value) :
    y.v*x.d*(a.d*b.d) = b.v*a.d*(x.d*y.d) := by
  rw [timesComm a.d b.d,timesComm x.d y.d]
  exact cross h x a

private theorem diffCross (h : Same x a) (g : Same y b) :
    (y.v*x.d-x.v*y.d)*(a.d*b.d)=(b.v*a.d-a.v*b.d)*(x.d*y.d) := by
  rw [subTimes,subTimes,cross h y b,cross' g x a]

private theorem carryWide {k w : Int} (h : Same x a) (g : Same y b) (e : Wide k w x y) :
    Wide k w a b := by
  have L := rightScale (mulPos a.pos b.pos) e
  unfold Wide at L ⊢
  rw [slide k,diffCross h g,←slide k,timesComm (k*_)] at L
  rw [slide w,timesComm (x.d*y.d),←slide w] at L
  rw [timesComm (w * (a.d*b.d))] at L
  exact unscale (mulPos x.pos y.pos) L
end Replay

private theorem grow {k w : Int} (p : 0<w) (c : Child x y u v)
    (s : Wide k w u v) : Wide k (w+1) x y := by
  have d := rightScale (mulPos x.pos y.pos) (orderJoin (refl w) (show 1≤w from p))
  apply tri d
  have eq : w+w=w*2 := by
    change w+w=w*(1+1)
    rw [distribute,timesComm w 1,Int.one_mul]
  rw [eq,slide]
  rcases c with ⟨m,o⟩|⟨m,o⟩ <;> rw [m,o] at s
  · have e : x.v*(2*(x.d*y.d))=x.d*(x.v*y.d)+x.d*(x.v*y.d) := by
      rw [switch x.v 2,switch x.v x.d]
      change (1+1:Int)*_ = _
      rw [distributeLeft,Int.one_mul]
    dsimp only [Wide,mid] at s
    rw [e,timesComm (_+_) x.d,distribute x.d,←subJoin,diag,comm 0,Int.add_zero,
        ←timesSub,switch k x.d,switch w x.d] at s
    exact unscale x.pos s
  · have e : y.v*(2*(x.d*y.d))=y.d*(y.v*x.d)+y.d*(y.v*x.d) := by
      rw [switch y.v 2,timesComm x.d y.d,switch y.v y.d]
      change (1+1:Int)*_ = _
      rw [distributeLeft,Int.one_mul]
    dsimp only [Wide,mid] at s
    rw [e,timesComm (_+_) y.d,distribute y.d,←subJoin,diag,Int.add_zero,
        ←timesSub,switch k y.d,timesComm _ y.d,switch w y.d] at s
    exact unscale y.pos s


/-- This coarse fuel is the magnitude of the scaled endpoint cross gap. -/
def fuel (k : Int) (a b : Value) : Nat :=
  (k*(b.v*a.d-a.v*b.d)).natAbs

private theorem small_enough (k : Int) (a b : Value) :
    ¬Wide k (Int.ofNat (fuel k a b)+1) a b := by
  intro bad
  have L : (Int.ofNat (fuel k a b)+1) ≤ k*(b.v*a.d-a.v*b.d) := by
    have E := scale (positive (fuel k a b)) (show 1≤a.d*b.d from mulPos a.pos b.pos)
    rw [timesComm _ 1,Int.one_mul] at E
    exact tri E bad
  have P : k*(b.v*a.d-a.v*b.d) ≤ Int.ofNat (fuel k a b) := by
    rcases Int.natAbs_eq (k*(b.v*a.d-a.v*b.d)) with e|e
    · rw [show k*(b.v*a.d-a.v*b.d) = Int.ofNat (fuel k a b) from e]
      exact refl _
    have N : (0:Int) ≤ Int.ofNat (fuel k a b) := by
      change Int.NonNeg (Int.ofNat (fuel k a b)-0)
      rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
      exact Int.NonNeg.mk _
    have G := negOrder N
    rw [Int.neg_zero] at G
    exact tri (e.symm ▸ G) N
  have R := tri L P
  have H : Int.ofNat (fuel k a b) < Int.ofNat (fuel k a b)+1 := by
    apply (gap _ _).mpr
    rw [Int.sub_eq_add_neg,asc,comm 1 (-Int.ofNat (fuel k a b)),←asc,inverse,comm 0 1,Int.add_zero]
    exact positive 0
  exact (noLt R) H

/-- Unlike the Prop-valued existence proof, the subdivision is a typed value.
    Stop early when the cell's exact width check passes. -/
def buildAux (k : Int) : (n : Nat) → (a b : Value) → le a b →
    ¬Wide k (Int.ofNat n+1) a b → Grid k a b
  | 0,a,b,ab,bound =>
    .leaf ab (fun H => bound (by
      change 1*(a.d*b.d)≤_
      rw [Int.one_mul]
      exact H))
  | n+1,a,b,ab,bound =>
    if H : b.d*a.d ≤ k*(b.v*a.d-a.v*b.d) then
      let h := halves ab
      let c := NormalizedGrid.norm (mid a b)
      let E := NormalizedGrid.same (mid a b)
      .join (buildAux k n a c (GaugeReplay.carryLe rfl E h.1) (fun e =>
        bound (grow (positive n) (.inl ⟨rfl,rfl⟩) (carryWide rfl E.symm e))))
        (buildAux k n c b (GaugeReplay.carryLe E rfl h.2) (fun e =>
          bound (grow (positive n) (.inr ⟨rfl,rfl⟩) (carryWide E.symm rfl e))))
    else .leaf ab (fun h => H (by rwa [timesComm b.d a.d]))

def build (k : Int) (a b : Value) (ab : le a b) : Grid k a b :=
  buildAux k (fuel k a b) a b ab (small_enough k a b)

def count {m : Int} : {x y : Value} → Grid m x y → Nat
  | _,_,.leaf _ _ => 1
  | _,_,.join l r => count l + count r

private def a := MovingWindow.atom 1
private def b := MovingWindow.atom 2
private def fixture : Grid 8 a b := build 8 a b (by decide)

#eval count fixture
#eval FixedScaleGuardScan.sample fixture |>.map (fun x => (x.v,x.d))
theorem fixture_count : count fixture = 16 := rfl

#print axioms build
#print axioms fixture_count
end NormalizedMidpointGrid
