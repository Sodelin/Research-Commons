import CachedStockSweep2220
set_option autoImplicit false
namespace CoefficientPole.QuadraticSlope2225
open ModulusZone (Value)
open CommonStockBracket2215 (Cell)
open BernsteinWindow (quad)
open BernsteinRawQuadratic (row)
open MasonGuardRational (read)
open RelationalTail (Sep)
open WindowSlope (le)

def location (D : Int) (H : 0<D) (u : Int) : Value := ⟨u,D,H⟩

theorem delta (c l q D x y : Int) :
    quad c l q D y-quad c l q D x = (y-x)*(l*D+q*(x+y)) := by
  have K (u : Int) : quad c l q D u = c*D*D + (l*D)*u+q*(u*u) := by
    unfold quad
    congr 1
    · congr 1; ac_rfl
    · rw [Int.mul_assoc]
  rw [K,K,Int.mul_add,Int.sub_mul,Int.sub_mul]
  have Q : (y-x)*(q*(x+y))=q*(y*y)-q*(x*x) := by
    simp only [Int.sub_mul,Int.mul_add,Int.mul_sub,Int.add_mul]
    have A : y*(q*x)=x*(q*y) := by ac_rfl
    have B : y*(q*y)=q*(y*y) := by ac_rfl
    have C : x*(q*x)=q*(x*x) := by ac_rfl
    rw [A,B,C]
    omega
  rw [←Int.sub_mul y x (q*(x+y)),Q,Int.mul_comm y (l*D),Int.mul_comm x (l*D)]
  omega

def leftSlope (l q : Int) (s : Cell) : Int := l*s.D+2*q*s.L
def rightSlope (l q : Int) (s : Cell) : Int := l*s.D+2*q*s.R

/-- Since the divided difference of a quadratic is affine in x+y,
    TWO signed endpoint derivative bounds control every interior secant. -/
theorem secant_floor (l q : Int) (s : Cell) {k x y : Int} (K : 0<k)
    (L : s.D≤k*leftSlope l q s) (R : s.D≤k*rightSlope l q s)
    (X : s.L≤x) (Y : y≤s.R) (O : x≤y) :
    s.D≤k*(l*s.D+q*(x+y)) := by
  have P : 2*s.L≤x+y := by omega
  have Q : x+y≤2*s.R := by omega
  have mul2 (v : Int) : (2*q)*v=q*(2*v) := by ac_rfl
  dsimp only [leftSlope,rightSlope] at L R
  rw [mul2] at L R
  by_cases Z : 0≤q
  · exact Int.le_trans L (Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left P Z) _) (Int.le_of_lt K))
  · have W := Int.mul_le_mul_of_nonneg_left Q (show 0≤ -q by omega)
    simp only [Int.neg_mul] at W
    exact Int.le_trans R (Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add_left (show q*(2*s.R)≤q*(x+y) by omega) _) (Int.le_of_lt K))

theorem increase (c l q : Int) (s : Cell) {k x y : Int} (K : 0<k)
    (L : s.D≤k*leftSlope l q s) (R : s.D≤k*rightSlope l q s)
    (X : s.L≤x) (Y : y≤s.R) (O : x≤y) :
    (y-x)*s.D≤k*(quad c l q s.D y-quad c l q s.D x) := by
  have M := Int.mul_le_mul_of_nonneg_left (secant_floor l q s K L R X Y O) (show 0≤y-x by omega)
  rw [delta]
  exact (show (y-x)*(k*(l*s.D+q*(x+y)))=k*((y-x)*(l*s.D+q*(x+y))) by ac_rfl) ▸ M

/-- Exact original quadratic rational readout: raw Horner carries one
    extra factor of the input stock in BOTH numerator and denominator. -/
theorem read_fields (c l q z : Int) (Z : 0<z) (D x : Int) (H : 0<D) :
    (read (row c l q z Z) (location D H x)).v = z*(D*quad c l q D x) ∧
    (read (row c l q z Z) (location D H x)).d = z*z*(D*D*D) := by
  simp only [MasonGuardRational.read,row,location,MasonGuardRational.E,List.map_cons,List.map_nil,
    FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,MovingWindow.atom]
  simp only [Int.mul_zero,Int.zero_add,Int.add_zero,Int.mul_one,Int.one_mul,quad,
    Int.mul_add,Int.add_mul]
  constructor <;> ac_rfl

theorem separated (c l q z : Int) (Z : 0<z) (s : Cell) {k h x y : Int} (K : 0<k) (H : 0<h)
    (L : s.D≤k*leftSlope l q s) (R : s.D≤k*rightSlope l q s)
    (X : s.L≤x) (Y : y≤s.R) (O : x≤y)
    (A : Sep h (location s.D s.pos x) (location s.D s.pos y)) :
    Sep (h*k*z) (read (row c l q z Z) (location s.D s.pos x))
      (read (row c l q z Z) (location s.D s.pos y)) := by
  let D := s.D
  let u := quad c l q D x
  let v := quad c l q D y
  have A0 : D*D≤h*((y-x)*D) := by
    rw [Int.sub_mul]
    exact A
  have A1 : D≤h*(y-x) := by
    apply Int.le_of_mul_le_mul_right _ s.pos
    simpa only [Int.mul_assoc] using A0
  have I : (y-x)*D≤k*(v-u) := increase c l q s K L R X Y O
  have B := Int.mul_le_mul_of_nonneg_right A1 (Int.le_of_lt s.pos)
  have C := Int.mul_le_mul_of_nonneg_left I (Int.le_of_lt H)
  have E : D*D≤(h*k)*(v-u) := by
    exact Int.le_trans B (by simpa only [Int.mul_assoc] using C)
  have P := Int.mul_le_mul_of_nonneg_left E
    (show 0≤(z*z*z*z)*(D*D*D*D) from Int.le_of_lt
      (Int.mul_pos (Int.mul_pos (Int.mul_pos Z Z) Z |> fun t => Int.mul_pos t Z)
        (Int.mul_pos (Int.mul_pos (Int.mul_pos s.pos s.pos) s.pos) s.pos)))
  have U := read_fields c l q z Z D x s.pos
  have V := read_fields c l q z Z D y s.pos
  unfold RelationalTail.Sep
  dsimp only [u,v] at P
  rw [U.1,U.2,V.1,V.2]
  rw [Int.mul_sub (h*k),Int.mul_sub] at P
  rw [Int.mul_sub]
  have E1 : (z*z*z*z)*(D*D*D*D)*(D*D) = (z*z*(D*D*D))*(z*z*(D*D*D)) := by ac_rfl
  have E2 (w : Int) : (z*z*z*z)*(D*D*D*D)*((h*k)*w) =
    (h*k*z)*(z*(D*w)*(z*z*(D*D*D))) := by ac_rfl
  rw [E1,E2,E2] at P
  exact P

private def stretch (x : Value) (g : Int) (G : 0<g) : Value :=
  ⟨x.v*g,x.d*g,Int.mul_pos x.pos G⟩

private theorem stretch_same (x : Value) (g : Int) (G : 0<g) :
    AdjacentSplice.Same x (stretch x g G) := by
  change x.v*(x.d*g)=(x.v*g)*x.d
  ac_rfl

private theorem stretch_floor (l q k : Int) (x : Value) (g : Int) (G : 0<g)
    (H : x.d≤k*(l*x.d+2*q*x.v)) :
    (stretch x g G).d≤k*(l*(stretch x g G).d+2*q*(stretch x g G).v) := by
  have V := Int.mul_le_mul_of_nonneg_right H (Int.le_of_lt G)
  simpa only [stretch,Int.add_mul,Int.mul_assoc] using V

/-- The stock is only a proof coordinate system, not a restriction on the input. -/
theorem rational (c l q z : Int) (Z : 0<z) (a b x y : Value) {k h : Int}
    (K : 0<k) (H : 0<h) (L : a.d≤k*(l*a.d+2*q*a.v)) (R : b.d≤k*(l*b.d+2*q*b.v))
    (X : le a x) (Y : le y b) (O : le x y) (A : Sep h x y) :
    Sep (h*k*z) (read (row c l q z Z) x) (read (row c l q z Z) y) := by
  let mul := @Int.mul_pos
  let ag := b.d*(x.d*y.d)
  let bg := a.d*(x.d*y.d)
  let xg := y.d*(a.d*b.d)
  let yg := x.d*(a.d*b.d)
  have AG : 0<ag := mul b.pos (mul x.pos y.pos)
  have BG : 0<bg := mul a.pos (mul x.pos y.pos)
  have XG : 0<xg := mul y.pos (mul a.pos b.pos)
  have YG : 0<yg := mul x.pos (mul a.pos b.pos)
  let a' := stretch a ag AG
  let b' := stretch b bg BG
  let x' := stretch x xg XG
  let y' := stretch y yg YG
  have da : b'.d=a'.d := by dsimp [a',b',stretch,ag,bg]; ac_rfl
  have dx : x'.d=a'.d := by dsimp [a',x',stretch,ag,xg]; ac_rfl
  have dy : y'.d=a'.d := by dsimp [a',y',stretch,ag,yg]; ac_rfl
  have SX := stretch_same x xg XG
  have SY := stretch_same y yg YG
  have SA := stretch_same a ag AG
  have SB := stretch_same b bg BG
  have X0 := GaugeReplay.carryLe SA SX X
  have Y0 := GaugeReplay.carryLe SY SB Y
  have O0 := GaugeReplay.carryLe SX SY O
  change a'.v*x'.d≤x'.v*a'.d at X0
  change y'.v*b'.d≤b'.v*y'.d at Y0
  change x'.v*y'.d≤y'.v*x'.d at O0
  rw [dx] at X0
  rw [dy,da] at Y0
  rw [dx,dy] at O0
  have X1 := Int.le_of_mul_le_mul_right X0 a'.pos
  have Y1 := Int.le_of_mul_le_mul_right Y0 a'.pos
  have O1 := Int.le_of_mul_le_mul_right O0 a'.pos
  let s : Cell := ⟨a'.v,b'.v,a'.d,a'.pos,Int.le_trans X1 (Int.le_trans O1 Y1)⟩
  have loc_eq (t : Value) (J : t.d=s.D) : location s.D s.pos t.v = t := by
    cases t with
    | mk v d P =>
      dsimp only at J
      subst d
      rfl
  have Ex := loc_eq x' dx
  have Ey := loc_eq y' dy
  have LL := stretch_floor l q k a ag AG L
  have RR := stretch_floor l q k b bg BG R
  change b'.d≤k*(l*b'.d+2*q*b'.v) at RR
  rw [da] at RR
  have T := separated c l q z Z s K H LL RR X1 Y1 O1
    (show Sep h (location s.D s.pos x'.v) (location s.D s.pos y'.v) from by
      rw [Ex,Ey]; exact GaugeReplay.carrySep SX SY A)
  rw [Ex,Ey] at T
  exact GaugeReplay.carrySep (MasonRootFiber.readInput _ SX.symm) (MasonRootFiber.readInput _ SY.symm) T

theorem descending (c l q z : Int) (Z : 0<z) (a b x y : Value) {k h : Int}
    (K : 0<k) (H : 0<h) (L : a.d≤k*(-(l*a.d+2*q*a.v))) (R : b.d≤k*(-(l*b.d+2*q*b.v)))
    (X : le a x) (Y : le y b) (O : le x y) (A : Sep h x y) :
    Sep (h*k*z) (read (row c l q z Z) y) (read (row c l q z Z) x) := by
  have t (v : Value) : -(l*v.d+2*q*v.v) = (-l)*v.d+2*(-q)*v.v := by
    simp only [Int.neg_add,Int.neg_mul,Int.mul_neg]
  rw [t] at L R
  have T := rational (-c) (-l) (-q) z Z a b x y K H L R X Y O A
  change Sep (h*k*z) (read (RowSignReflection.reflected (row c l q z Z)) x)
    (read (RowSignReflection.reflected (row c l q z Z)) y) at T
  rw [RowSignReflection.read_eq,RowSignReflection.read_eq] at T
  unfold RelationalTail.Sep at T ⊢
  dsimp only [OrientedCut.neg] at T
  rw [Int.neg_mul,Int.neg_mul,show (read (row c l q z Z) x).d*(read (row c l q z Z) y).d =
    (read (row c l q z Z) y).d*(read (row c l q z Z) x).d by ac_rfl] at T
  exact (show -((read (row c l q z Z) y).v*(read (row c l q z Z) x).d) -
    -((read (row c l q z Z) x).v*(read (row c l q z Z) y).d) =
    (read (row c l q z Z) x).v*(read (row c l q z Z) y).d -
    (read (row c l q z Z) y).v*(read (row c l q z Z) x).d by omega) ▸ T

#print axioms descending
#print axioms rational
#print axioms delta
#print axioms secant_floor
#print axioms increase
#print axioms separated
end CoefficientPole.QuadraticSlope2225
