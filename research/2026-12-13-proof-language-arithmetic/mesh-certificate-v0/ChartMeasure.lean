import ChartDrift
set_option autoImplicit false
namespace ChartChord
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CircleChart (sq sqGap Vertex Bottom Top top_test triangle dominate)
open GaugeLedger (unit)
open EndpointMotion (add)
variable {k n m : Int} {x y u v : Value} {a b c d : Int}
variable {P Q P' Q' : Site} {R S U V : Vertex}

private theorem bracket (ha : 0≤a) (hb : 0<b) :
    ∃ j : Int, 0≤j ∧ sq j*b ≤ a ∧ a ≤ sq (j+1)*b := by
  have scan (i : Nat) (e : a ≤ sq (Int.ofNat i)*b) :
      ∃ j : Int, 0≤j ∧ sq j*b ≤ a ∧ a ≤ sq (j+1)*b := by
    induction i with
    | zero =>
      refine ⟨0,refl _,?_,?_⟩
      · rw [sq,zeroTimes,zeroTimes];exact ha
      change a≤0*0*b at e
      rw [zeroTimes,zeroTimes] at e
      exact tri e (weak (mulPos (positive 0) hb))
    | succ i ih =>
      by_cases q : sq (Int.ofNat i)*b<a
      · exact ⟨_,show 0≤Int.ofNat i from by
          change Int.NonNeg (Int.ofNat i-0)
          rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
          exact Int.NonNeg.mk _,weak q,e⟩
      exact ih (order q)
  have h : 0<a+1 := orderJoin ha (refl 1)
  obtain ⟨j,t⟩ := oneRep h
  apply scan (j+1)
  rw [←t]
  have r := rightScale h (show 1≤a+1 from h)
  rw [Int.one_mul] at r
  have p := scale (mulPos h h) (show 1≤b from hb)
  rw [timesComm _ 1,Int.one_mul] at p
  exact tri (weak (show a<a+1 from refl _)) (tri r p)

def Receipt (k : Int) (R S : Vertex) (p : Value) :=
  Bottom R S p ∧ ∃ q, Top R S q ∧ ¬Sep k p q

-- A lower and an upper root receipt at consecutive integer ticks.
theorem measure (R S : Vertex) (hk : 0<k) : ∃ p, Receipt k R S p := by
  have d := mulPos S.pos R.pos
  have h := mulPos (positive 1) hk
  have r : 0≤sqGap S.num R.num S.den R.den := by
    have f := orderJoin (CircleChart.nn (S.num.1*R.den-R.num.1*S.den))
      (CircleChart.nn (S.num.2*R.den-R.num.2*S.den))
    rw [Int.add_zero] at f
    exact f
  obtain ⟨j,u,v,w⟩ := bracket
    (CircleChart.nonneg (CircleChart.nonneg (weak (positive 15)) r) (weak (mulPos h h)))
    (mulPos d d)
  refine ⟨⟨j,_,h⟩,⟨u,v⟩,⟨j+1,_,h⟩,top_test.mpr ⟨weak (show 0<j+1 from orderJoin u (refl 1)),w⟩,?_⟩
  change ¬(2*k)*(2*k) ≤ k*((j+1)*(2*k)-j*(2*k))
  rw [comm j,distributeLeft,Int.one_mul,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  have e := ltScale hk (show (1:Int)<2 by decide)
  rw [timesComm _ 1,Int.one_mul,timesComm k] at e
  rw [timesComm k (2*k)]
  exact noLt' (ltScale h e)
  where noLt' {a b : Int} (w : a<b) : ¬b≤a := fun f => noLt f w

def effort (k : Int) := 2*(8*(8*k))
theorem effort_pos (h : 0<k) : 0<effort k := CircleCompletion.demand_pos h

theorem weaken {k n : Int} (hk : 0<k) (h : k≤n) (s : Sep k x y) : Sep n x y :=
  tri s (rightScale ((gap _ _).mp (RelationalTail.pos hk s)) h)

theorem compare (hk : 0<k) (f : SameSite P P') (g : SameSite Q' Q)
    (a : Seen (effort k) P R) (b : Seen (effort k) Q S)
    (c : Seen (effort k) P' U) (d : Seen (effort k) Q' V)
    (r : Bottom R S x) (t : Receipt (2*k) U V y) : ¬Sep k y x := by
  obtain ⟨_,q,h,w⟩ := t
  have j := mulPos (positive 7) hk
  have e := dominate r (triangle (triangle (drift j f a c) h) (drift j g d b))
  intro z
  have z' := (RelationalTail.split (CutMesh.right hk e z) q).resolve_left w
  rw [CircleChart.sym (add _ q)] at z'
  exact (RelationalTail.split z' (add (unit j) q)).elim (CircleCompletion.shift q hk)
    (CircleCompletion.shift _ hk)

#print axioms measure
#print axioms effort_pos
#print axioms weaken
#print axioms compare
end ChartChord
