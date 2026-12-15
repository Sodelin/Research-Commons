import TruncatedSquare
set_option autoImplicit false
namespace TruncatedGerm
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open AdjacentSplice (delta Same)
open EndpointMotion (add)
open WindowSlope (le)
open MovingWindow (atom Near)
open RelationalTail (Sep)
open TruncatedSquare
open FamilyFTC (shiftSep)
open Spike.Stack (symV)
variable {x y : Value} {j : Int}
private theorem trans {z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)



private theorem nn {x : Value} (h : 0≤x.v) : le (atom 0) x := by
  dsimp only [le,atom]
  rw [zeroTimes,timesComm x.v,Int.one_mul]
  exact h

private theorem same_sup {x : Value} (h : 0≤x.v) : le x (add x x) := by
  unfold le add AdjacentSplice.plus
  rw [distributeLeft,←slide]
  have g := scale x.pos h
  rw [timesComm x.d x.v,Int.mul_zero] at g
  have k := scale x.pos g
  rw [timesComm x.d (x.v*x.d),Int.mul_zero] at k
  have j := orderJoin (refl ((x.v*x.d)*x.d)) k
  rw [Int.add_zero] at j
  exact j

private theorem gap_pos (hx : ¬0<x.v) (hy : 0<y.v) : 0<delta y x := by
  apply (gap _ _).mp
  have p := rightScale y.pos (order hx)
  rw [zeroTimes] at p
  exact weakStrict p (mulPos hy x.pos)

theorem cross_bounds (hx : ¬0<x.v) (hy : 0<y.v) (p : 0<delta y x) :
    le (atom 0) (crossing x y p) ∧ le (crossing x y p) y := by
  constructor
  · exact nn (weak (mulPos (mulPos hy hy) x.pos))
  dsimp only [le,crossing]
  have n := rightScale y.pos (order hx)
  rw [zeroTimes] at n
  have l := negOrder n
  rw [Int.neg_zero] at l
  have b := orderJoin (refl (y.v*x.d)) l
  rw [Int.add_zero,←Int.sub_eq_add_neg] at b
  have r := scale (mulPos hy y.pos) b
  change y.v*y.d*(y.v*x.d)≤y.v*y.d*delta y x at r
  rw [slide,slide,switch y.d y.v,←slide y.v y.v, timesComm y.d x.d,←slide,switch y.v y.d] at r
  rw [switch y.d y.v] at r
  exact r

private theorem two (h : Near (2*j) x y) : Near j (add x x) (add y y) := by
  refine ⟨?_,?_⟩
  · intro c
    cases RelationalTail.split c (add x y) with
    | inl l =>
      rw [symV x y] at l
      exact h.1 ((shiftSep x y x _).mp l)
    | inr l => exact h.1 ((shiftSep x y y _).mp l)
  intro c
  cases RelationalTail.split c (add y x) with
  | inl l =>
    rw [symV y x] at l
    exact h.2 ((shiftSep y x y _).mp l)
  | inr l => exact h.2 ((shiftSep y x x _).mp l)

private theorem mixed_gap (hj : 0<j) (hx : ¬0<x.v) (hy : 0<y.v)
    (h : Near (2*j) x y) : ¬Sep j (atom 0) (add y y) := by
  have g : le x (atom 0) := by
    dsimp only [le,atom]
    rw [timesComm x.v,Int.one_mul,zeroTimes]
    exact order hx
  have r := two (x:=atom 0) (y:=y) (j:=j)
    ⟨fun bad => h.1 (CutMesh.left (mulPos (show (0:Int)<2 from positive 1) hj) g bad),
      fun bad => noLt (nn (weak hy)) (RelationalTail.pos (mulPos (show (0:Int)<2 from positive 1) hj) bad)⟩
  exact r.1

private theorem inside_near {u v l r : Value} (hj : 0<j) (w : ¬Sep j l r)
    (hu : le l u ∧ le u r) (hv : le l v ∧ le v r) : Near j u v :=
  ⟨fun h => w (CutMesh.left hj hu.1 (CutMesh.right hj hv.2 h)),
   fun h => w (CutMesh.left hj hv.1 (CutMesh.right hj hu.2 h))⟩

theorem near_diagonal (hj : 0<j) (h : Near (2*j) x y) : Near j (sec x y) (germ x) := by
  unfold sec germ
  by_cases hx : 0<x.v
  · rw [dif_pos hx,if_pos hx]
    by_cases hy : 0<y.v
    · rw [dif_pos hy,symV x y]
      have n := FiniteModulusSum.monotone (x:=x) (y:=y) hj (FiniteModulusSum.int_sum j j hj hj).1
      have eq : 2*j=j+j := by
        rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
      rw [eq] at h
      exact ⟨fun e => (n h).2 ((shiftSep y x x j).mp e),fun e => (n h).1 ((shiftSep x y x j).mp e)⟩
    rw [dif_neg hy]
    have q := cross_bounds hy hx (gap_pos hy hx)
    exact inside_near hj (mixed_gap hj hy hx ⟨h.2,h.1⟩)
      ⟨q.1,trans q.2 (same_sup (weak hx))⟩ ⟨trans (nn (weak hx)) (same_sup (weak hx)),refl _⟩
  rw [dif_neg hx,if_neg hx]
  by_cases hy : 0<y.v
  · rw [dif_pos hy]
    have q := cross_bounds hx hy (gap_pos hx hy)
    exact inside_near hj (mixed_gap hj hx hy h)
      ⟨q.1,trans q.2 (same_sup (weak hy))⟩ ⟨refl _,trans (nn (weak hy)) (same_sup (weak hy))⟩
  rw [dif_neg hy]
  have no : ¬Sep j (atom 0) (atom 0) := fun e => noLt (refl _) (RelationalTail.pos hj e)
  exact ⟨no,no⟩


theorem germ_mod (hj : 0<j) (h : Near (2*j) x y) : Near j (germ x) (germ y) := by
  unfold germ
  by_cases hx : 0<x.v
  · rw [if_pos hx]
    by_cases hy : 0<y.v
    · rw [if_pos hy]
      exact two h
    rw [if_neg hy]
    exact inside_near hj (mixed_gap hj hy hx ⟨h.2,h.1⟩)
      ⟨trans (nn (weak hx)) (same_sup (weak hx)),refl _⟩
      ⟨refl _,trans (nn (weak hx)) (same_sup (weak hx))⟩
  rw [if_neg hx]
  by_cases hy : 0<y.v
  · rw [if_pos hy]
    exact inside_near hj (mixed_gap hj hx hy h)
      ⟨refl _,trans (nn (weak hy)) (same_sup (weak hy))⟩
      ⟨trans (nn (weak hy)) (same_sup (weak hy)),refl _⟩
  rw [if_neg hy]
  have no : ¬Sep j (atom 0) (atom 0) := fun e => noLt (refl _) (RelationalTail.pos hj e)
  exact ⟨no,no⟩

open FiniteIntervalBounds (Bounded bounded_add)
theorem bounded_sec {M : Int} (hm : 0<M) (bx : Bounded M x) (by' : Bounded M y) :
    Bounded (M+M) (sec x y) := by
  have i := FiniteModulusSum.int_sum M M hm hm
  have z : Bounded M (atom 0) := by
    have h : -M≤0 := by
      have h := negOrder (weak hm)
      rwa [Int.neg_zero] at h
    exact ⟨rightScale (positive 0) h,rightScale (positive 0) (weak hm)⟩
  unfold sec
  by_cases hx : 0<x.v
  · rw [dif_pos hx]
    by_cases hy : 0<y.v
    · rw [dif_pos hy]
      exact bounded_add bx by'
    rw [dif_neg hy]
    have q := cross_bounds hy hx (gap_pos hy hx)
    exact PacketFiniteBound.weaken i.1 ⟨trans z.1 q.1,trans q.2 bx.2⟩
  rw [dif_neg hx]
  by_cases hy : 0<y.v
  · rw [dif_pos hy]
    have q := cross_bounds hx hy (gap_pos hx hy)
    exact PacketFiniteBound.weaken i.1 ⟨trans z.1 q.1,trans q.2 by'.2⟩
  rw [dif_neg hy]
  exact PacketFiniteBound.weaken i.1 z

theorem value_mod (a b : Value) : CompletedPacket.ValueMod val a b := by
  obtain ⟨M,hM,w⟩ := CubicTiltFTC.major a b
  have h2 : 0<M+M := tri hM (FiniteModulusSum.int_sum M M hM hM).1
  intro j hj
  exact ⟨_,mulPos hj h2,fun x y hx hy near =>
    RateContinuity.pull hj (change x y) (bounded_sec hM (w x hx) (w y hy)) near⟩

#print axioms germ_mod
#print axioms bounded_sec
#print axioms value_mod
#print axioms cross_bounds
#print axioms near_diagonal
end TruncatedGerm
