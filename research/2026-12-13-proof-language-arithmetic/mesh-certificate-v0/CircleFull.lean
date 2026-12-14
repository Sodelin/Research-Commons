import CircleArc
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open MovingWindow (atom Near)
open RelationalTail (Sep Lower Upper Family Supply Late Cauchy Below mid)
open MixedMesh (stage)
open StepMesh (Grid)
open WindowSlope (le)
open SimplePole (imag mag)
variable {k : Int} {x y z l u v w : Value}

private theorem between (h : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have a := orderJoin (refl (x.v*y.d)) h
  have b := orderJoin h (refl (y.v*x.d))
  have q (a : Int) : a+a=2*a := by
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  rw [q] at a b
  have f := rightScale x.pos a
  have g := rightScale y.pos b
  dsimp only [le,mid]
  rw [slide,slide x.v,switch 2 x.v,timesComm y.d x.d] at f
  rw [slide 2,slide y.v,switch 2 y.v] at g
  exact ⟨f,g⟩

private theorem pair (hk : 0<k) (a : Near k x z) (b : Near k y z) :
    Near k (mid x y) z := by
  have r {x y : Value} (a : Near k x z) (b : Near k y z) (e : le x y) : Near k (mid x y) z :=
    ⟨fun f => a.1 (CutMesh.left hk (between e).1 f),
      fun f => b.2 (CutMesh.right hk (between e).2 f)⟩
  by_cases h : y.v*x.d<x.v*y.d
  · have t : mid x y=mid y x := by
      unfold mid
      congr 1
      · exact comm _ _
      rw [timesComm x.d]
    rw [t]
    exact r b a (weak h)
  exact r a b (order h)

-- Each independent receipt uses a separate rational partition and
-- independent length brackets; each already reports 4× its quadrant.
def whole : Family := fun n z => ∃ a b c d, readings n a ∧ readings n b ∧
  readings n c ∧ readings n d ∧ z=mid (mid a b) (mid c d)

theorem whole_supply : Supply whole := by
  intro n
  obtain ⟨x,m,e,h⟩ := supply n
  exact ⟨_,m,e,x,x,x,x,h,h,h,h,rfl⟩

theorem simultaneous (hk : 0<k) : ∃ n, ∀ x y, Late whole n x → Late imag n y → Near k x y := by
  obtain ⟨n,e⟩ := compare hk
  refine ⟨n,?_⟩
  rintro _ y ⟨m,h,a,b,c,d,i,j,l,r,rfl⟩ q
  exact pair hk (pair hk (e a y ⟨m,h,i⟩ q) (e b y ⟨m,h,j⟩ q))
    (pair hk (e c y ⟨m,h,l⟩ q) (e d y ⟨m,h,r⟩ q))

theorem whole_cauchy : Cauchy whole := by
  intro k hk
  obtain ⟨n,e⟩ := simultaneous (mulPos (positive 1) hk)
  obtain ⟨z,q⟩ := (PolygonChord.polygon _ SimplePole.ready (-1) false).1.1 n
  exact ⟨n,fun x y l r h => (RelationalTail.split h z).elim (e y z r q).1 (e x z l q).2⟩

theorem whole_tests (p : Value) :
    (Lower whole p ↔ Lower imag p) ∧ (Upper whole p ↔ Upper imag p) := by
  apply FixedSorted.both whole_supply (PolygonChord.polygon _ SimplePole.ready (-1) false).1.1
  constructor
  · intro k hk
    obtain ⟨n,e⟩ := simultaneous hk
    exact ⟨n,fun x y l r => (e x y l r).2⟩
  intro k hk
  obtain ⟨n,e⟩ := simultaneous hk
  exact ⟨n,fun x y l r => (e y x r l).1⟩


def spin : Nat → Int × Int → Int × Int
  | 0,p => p
  | n+1,p => turn (spin n p)

theorem isometry (n : Nat) (x y : Value) :
    sqGap (spin n (corner y)) (spin n (corner x)) (mag y) (mag x)=distNum x y := by
  induction n with
  | zero => rfl
  | succ n h => exact (rotation _ _ _ _).trans h

theorem seam (n : Nat) :
    (spin n (corner (atom 1))).1*mag (atom 0)=(spin (n+1) (corner (atom 0))).1*mag (atom 1) ∧
    (spin n (corner (atom 1))).2*mag (atom 0)=(spin (n+1) (corner (atom 0))).2*mag (atom 1) := by
  induction n with
  | zero => decide
  | succ n h =>
    constructor
    · dsimp only [spin,turn]
      have a (x y : Int) : (-x)*y= -(x*y) := by rw [timesComm,timesNeg,timesComm]
      rw [a,a]
      exact congrArg Neg.neg h.2
    exact h.1

theorem return_four (p : Int × Int) : spin 4 p=p := by
  dsimp only [spin,turn]
  rw [Int.neg_neg,Int.neg_neg]

#print axioms isometry
#print axioms seam
#print axioms return_four
#print axioms whole_supply
#print axioms simultaneous
#print axioms whole_cauchy
#print axioms whole_tests
end CircleChart
