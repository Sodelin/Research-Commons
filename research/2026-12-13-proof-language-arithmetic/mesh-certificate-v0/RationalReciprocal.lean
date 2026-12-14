import PlaneBox
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}


def Away (n : Int) (x : Value) := x.d≤n*x.v ∨ x.d≤n*(-x.v)
def inv (x : Value) : Value :=
  if p : 0<x.v then ⟨x.d,x.v,p⟩ else if q : 0< -x.v then ⟨-x.d,-x.v,q⟩ else atom 0

theorem nt (x y : Int) : (-x)*y= -(x*y) := by rw [timesComm,timesNeg,timesComm]
theorem box : Box m x ↔ -(m*x.d) ≤ x.v ∧ x.v ≤ m*x.d := by
  dsimp only [Box,le,atom]
  rw [nt,timesComm x.v,Int.one_mul]

private theorem contra {r : Int} (v : 0< -r) : ¬0<r := by
  intro p
  have z := negOrder (weak p)
  rw [Int.neg_zero] at z
  exact noLt z v

theorem inv_box (p : 0<n) (h : Away n x) : Box n (inv x) := by
  have l := negOrder (weak x.pos)
  rw [Int.neg_zero] at l
  apply box.mpr
  unfold inv
  rcases h with e|e
  · have q := reflectPos p (tri x.pos e)
    rw [dif_pos q]
    exact ⟨tri (negOrder e) (tri l (weak x.pos)),e⟩
  have q := reflectPos p (tri x.pos e)
  rw [dif_neg (contra q),dif_pos q]
  exact ⟨negOrder e,tri l (tri (weak x.pos) e)⟩

theorem inv_exact (p : 0<n) (h : Away n x) : Same (mul x (inv x)) (atom 1) := by
  unfold inv
  rcases h with e|e
  · rw [dif_pos (reflectPos p (tri x.pos e))]
    dsimp only [Same,mul,atom]
    rw [timesComm _ 1,Int.one_mul,Int.one_mul,timesComm]
  have q := reflectPos p (tri x.pos e)
  rw [dif_neg (contra q),dif_pos q]
  dsimp only [Same,mul,atom]
  rw [timesComm _ 1,Int.one_mul,Int.one_mul,timesNeg,timesNeg,timesComm]

theorem inv_near (p : 0<n) (h : Away n x) (j : Away n y) (d : Near (k*(n*n)) x y) :
    Near k (inv x) (inv y) := by
  have lift {u v : Value} {r s q : Int} (a : u.d≤n*r) (b : v.d≤n*s)
      (w : r*s ≤ k*q) : u.d*v.d ≤ k*(n*n)*q := by
    have f := tri (rightScale v.pos a) (scale (tri u.pos a) b)
    rw [slide n r,switch r n,←slide n n] at f
    have g := tri f (scale (mulPos p p) w)
    rw [switch (n*n),←slide] at g
    exact g
  have test {x y : Value} (a : Away n x) (b : Away n y)
      (g : Sep k (inv x) (inv y)) : Sep (k*(n*n)) x y ∨ Sep (k*(n*n)) y x := by
    unfold inv at g
    rcases a with e|e
    · rw [dif_pos (reflectPos p (tri x.pos e))] at g
      rcases b with f|f
      · rw [dif_pos (reflectPos p (tri y.pos f))] at g
        dsimp only [RelationalTail.Sep] at g
        rw [timesComm,timesComm y.d,timesComm x.d] at g
        exact .inr (lift f e g)
      have q := reflectPos p (tri y.pos f)
      rw [dif_neg (contra q),dif_pos q] at g
      dsimp only [RelationalTail.Sep] at g
      rw [nt y.d,timesNeg x.d,Int.sub_eq_add_neg,Int.neg_neg,comm (-_),timesComm x.d,timesComm y.d] at g
      exact .inl (lift e f g)
    have q := reflectPos p (tri x.pos e)
    rw [dif_neg (contra q),dif_pos q] at g
    rcases b with f|f
    · rw [dif_pos (reflectPos p (tri y.pos f))] at g
      dsimp only [RelationalTail.Sep] at g
      rw [nt x.d,timesNeg y.d,Int.sub_eq_add_neg,Int.neg_neg,comm (-_),timesComm x.d,timesComm y.d] at g
      exact .inl (lift e f g)
    have r := reflectPos p (tri y.pos f)
    rw [dif_neg (contra r),dif_pos r] at g
    dsimp only [RelationalTail.Sep] at g
    rw [timesComm,nt y.d,nt x.d,timesNeg y.d,timesNeg x.d,Int.neg_neg,Int.neg_neg,
      timesComm y.d,timesComm x.d] at g
    exact .inr (lift f e g)
  exact ⟨fun q => (test h j q).elim d.1 d.2,fun q => (test j h q).elim d.2 d.1⟩
#print axioms box
#print axioms inv_exact
#print axioms inv_box
#print axioms inv_near
end RationalProgram
