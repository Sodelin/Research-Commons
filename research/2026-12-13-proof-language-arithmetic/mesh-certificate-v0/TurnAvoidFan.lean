import TurnSeparate
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

open ModulusZone (Value)
open CircleChart (vertex X Y)
open SimplePole (mag)
variable {i j n : Nat}
def width (n : Nat) : Int := Int.ofNat (n+1)
def parameter (n j : Nat) : Value := ⟨Int.ofNat j,width n,positive n⟩
def ray (n j : Nat) := vertex 0 (parameter n j)
def threshold (n : Nat) := 4*width n+1
theorem threshold_pos (n : Nat) : 0<threshold n :=
  orderJoin (weak (mulPos (positive 3) (positive n))) (refl 1)
theorem certified (n j : Nat) : UnitVertex (ray n j) := CircleChart.vertex_unit _ _

private theorem cast (h : i≤j) : Int.ofNat i ≤ Int.ofNat j := by
  obtain ⟨d,rfl⟩ := Nat.le.dest h
  change Int.NonNeg (Int.ofNat i+Int.ofNat d-Int.ofNat i)
  rw [comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem init (i : Nat) : 0≤Int.ofNat i := cast (Nat.zero_le _)

private theorem twice (x : Int) : 2*x=x+x := by
  rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]

private theorem upper (e : j≤n) :
    (ray n j).den≤2*(width n*width n) := by
  have p : Int.ofNat j≤width n := cast (Nat.le_succ_of_le e)
  have q := tri (CircleChart.scale0 (init j) p) (rightScale (positive n) p)
  rw [twice]
  exact orderJoin q (refl _)

private theorem lower (e : i<j) :
    2*(width n*(width n*width n)) ≤ det (ray n i).num (ray n j).num := by
  let x := parameter n i
  let y := parameter n j
  have p : 0<width n := positive n
  have f := (gap (Int.ofNat i) (Int.ofNat j)).mp (cast e)
  have g : width n≤AdjacentSplice.delta y x := by
    have g := rightScale p (show 1≤Int.ofNat j-Int.ofNat i from f)
    rw [Int.one_mul,subTimes] at g
    exact g
  have t := orderJoin (refl (width n*width n)) (CircleChart.nonneg (init i) (init j))
  rw [Int.add_zero] at t
  change _ ≤ X x*Y y-Y x*X y
  rw [ChartOrder.identity]
  exact scale (positive 1) (tri (rightScale (mulPos p p) g) (scale (tri p g) t))

theorem spread (e : i<j) (f : j≤n) :
    apart (threshold n) (ray n i) (ray n j) := by
  have p : 0<width n := positive n
  have w := mulPos p p
  have h := mulPos (positive 1) w
  have lo := mulPos (positive 1) (mulPos p w)
  have u := tri (scale (ray n i).pos (upper f)) (rightScale h (upper (Nat.le_trans (Nat.le_of_lt e) f)))
  have g := orderJoin u u
  have t : 2*(2*(width n*width n)*(2*(width n*width n))) =
      (4*width n)*(2*(width n*(width n*width n))) := by
    rw [show (4:Int)=2*2 from rfl]
    apply anti <;> simp only [timesComm,slide,switch] <;> exact refl _
  rw [twice] at t
  rw [t] at g
  apply weakStrict g
  have y := ltScale lo (show 4*width n<threshold n from refl _)
  rw [timesComm _ (4*width n),timesComm _ (threshold n)] at y
  exact tri y (scale (threshold_pos n) (lower e))

#print axioms threshold_pos
#print axioms certified
#print axioms spread
end TurnFlux
