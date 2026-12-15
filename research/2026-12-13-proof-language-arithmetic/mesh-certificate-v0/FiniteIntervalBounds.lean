import FiniteScalarRank
set_option autoImplicit false
namespace FiniteIntervalBounds
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (atom)
open EndpointMotion (add)
open RealLinear (mul)
open SignedOrderCore PairArithmetic

def Bounded (M : Int) (x : Value) := le (atom (-M)) x ∧ le x (atom M)

private theorem asInt (M : Int) (x : Value) :
    Bounded M x ↔ (-M)*x.d≤x.v ∧ x.v≤M*x.d := by
  unfold Bounded le
  dsimp only [atom]
  rw [timesComm x.v 1,Int.one_mul]

private theorem nonnegMono {a b t : Int} (h : 0≤t) (e : a≤b) : t*a≤t*b := by
  by_cases q : 0<t
  · exact scale q e
  have eq : t=0 := anti (order q) h
  rw [eq,zeroTimes,zeroTimes]
  exact refl _

private theorem nMul {a b : Int} (ha : 0≤a) (hb : 0≤b) : 0≤a*b := by
  have q := nonnegMono ha hb
  rw [Int.mul_zero] at q
  exact q

private theorem negMul (a b : Int) : (-a)*b = -(a*b) := by
  rw [timesComm (-a) b,timesNeg,timesComm b a]

private theorem posProduct {u v A B : Int} (hu : 0≤u) (hv : 0≤v)
    (ua : u≤A) (vb : v≤B) : 0≤u*v ∧ u*v≤A*B := by
  have t := nonnegMono hv ua
  rw [timesComm v u,timesComm v A] at t
  exact ⟨nMul hu hv,tri t (nonnegMono (tri hu ua) vb)⟩

theorem product_int {u v A B : Int} (ha : 0≤A) (hb : 0≤B)
    (x : -A≤u ∧ u≤A) (y : -B≤v ∧ v≤B) :
    -(A*B)≤u*v ∧ u*v≤A*B := by
  have n := negOrder (nMul ha hb)
  rw [Int.neg_zero] at n
  by_cases i : u<0
  · have a : -u≤A := by
      have t := negOrder x.1
      rw [Int.neg_neg] at t
      exact t
    have up : 0≤ -u := by
      have t := negOrder (weak i)
      rwa [Int.neg_zero] at t
    by_cases j : v<0
    · have b : -v≤B := by
        have t := negOrder y.1
        rw [Int.neg_neg] at t
        exact t
      have vp : 0≤ -v := by
        have t := negOrder (weak j)
        rwa [Int.neg_zero] at t
      have q := posProduct up vp a b
      rw [negMul, timesNeg, Int.neg_neg] at q
      exact ⟨tri n q.1,q.2⟩
    have q := posProduct up (order j) a y.2
    rw [negMul] at q
    have lo := negOrder q.2
    have hi := negOrder q.1
    rw [Int.neg_neg] at lo
    rw [Int.neg_neg,Int.neg_zero] at hi
    exact ⟨lo,tri hi (nMul ha hb)⟩
  by_cases j : v<0
  · have b : -v≤B := by
      have t := negOrder y.1
      rw [Int.neg_neg] at t
      exact t
    have vp : 0≤ -v := by
      have t := negOrder (weak j)
      rwa [Int.neg_zero] at t
    have q := posProduct (order i) vp x.2 b
    rw [timesNeg] at q
    have lo := negOrder q.2
    have hi := negOrder q.1
    rw [Int.neg_neg] at lo
    rw [Int.neg_neg,Int.neg_zero] at hi
    exact ⟨lo,tri hi (nMul ha hb)⟩
  have q := posProduct (order i) (order j) x.2 y.2
  exact ⟨tri n q.1,q.2⟩

theorem bounded_mul {M N : Int} (hm : 0≤M) (hn : 0≤N) {x y : Value}
    (hx : Bounded M x) (hy : Bounded N y) : Bounded (M*N) (mul x y) := by
  have p := asInt M x |>.mp hx
  have q := asInt N y |>.mp hy
  rw [negMul] at p q
  have e := product_int (nMul hm (weak x.pos)) (nMul hn (weak y.pos)) p q
  apply (asInt _ _).mpr
  dsimp only [mul]
  simp only [negMul,timesNeg,slide,timesComm,switch] at e ⊢
  exact e

theorem bounded_add {M N : Int} {x y : Value}
    (hx : Bounded M x) (hy : Bounded N y) : Bounded (M+N) (add x y) := by
  have p := asInt M x |>.mp hx
  have q := asInt N y |>.mp hy
  have l := orderJoin (rightScale y.pos p.1) (scale x.pos q.1)
  have u := orderJoin (rightScale y.pos p.2) (scale x.pos q.2)
  apply (asInt _ _).mpr
  dsimp only [add, AdjacentSplice.plus]
  rw [flipSum,distributeLeft,distributeLeft]
  simp only [slide,timesComm,switch] at l u ⊢
  exact ⟨l,u⟩

#print axioms product_int
#print axioms bounded_mul
#print axioms bounded_add
end FiniteIntervalBounds
