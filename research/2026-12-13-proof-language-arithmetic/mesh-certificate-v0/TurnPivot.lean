import TurnHemisphere
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}
variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}



private theorem positive_hit (h : 0<k) (u : hit k P Q) :
    0<det P.num Q.num := reflectPos h (tri (mulPos P.pos Q.pos) u)

private theorem nonneg (d : 0<x) (e : 0≤y) : 0≤x*y := by
  have w := scale d e
  rw [Int.mul_zero] at w
  exact w

theorem scan_trans (a : 0<det U.num A.num) (b : 0<det U.num B.num) (p : 0<det U.num P.num)
    (ab : 0≤det A.num B.num) (bp : 0≤det B.num P.num) : 0≤det A.num P.num := by
  have g := orderJoin (nonneg a bp) (nonneg p ab)
  rw [Int.add_zero, plucker] at g
  apply unscale b
  rw [Int.mul_zero]
  exact g

/-- Select an extreme direction; no assertion about sorting arbitrary cyclic data. -/
def first (F : Nat → Vertex) : Nat → Nat
  | 0 => 0
  | n+1 => let j := first F n
           if 0≤det (F j).num (F (n+1)).num then j else n+1

theorem first_le (F : Nat → Vertex) (n : Nat) : first F n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [first]
    split
    · exact Nat.le_succ_of_le ih
    exact Nat.le_refl _

private theorem itself (P : Vertex) : 0≤det P.num P.num := by
  rw [det,timesComm P.num.2,diag]
  exact refl _

theorem first_min (e : ∀ j, j≤n → 0<det U.num (F j).num) :
    ∀ j, j≤n → 0≤det (F (first F n)).num (F j).num := by
  induction n with
  | zero =>
    intro j h
    rw [Nat.eq_zero_of_le_zero h]
    exact itself _
  | succ n ih =>
    have r := ih (fun j h => e j (Nat.le_succ_of_le h))
    intro j h
    rw [first]
    split
    next p =>
      rcases Nat.eq_or_lt_of_le h with q|q
      · rw [q]; exact p
      exact r j (Nat.le_of_lt_succ q)
    next p =>
      have t := negOrder (order (x:=det (F (first F n)).num (F (n+1)).num)
        (fun u => p (weak u)))
      rw [Int.neg_zero,←reverse] at t
      rcases Nat.eq_or_lt_of_le h with q|q
      · rw [q];exact itself _
      exact scan_trans (e _ (Nat.le_refl _)) (e _ (Nat.le_succ_of_le (first_le F n)))
        (e j h) t (r _ (Nat.le_of_lt_succ q))

private theorem det_upper (a : UnitVertex A) (p : UnitVertex P) :
    det A.num P.num≤A.den*P.den := by
  have u := (RealTurn.bar_sample (RealTurn.fix a (positive 0))).1
  rw [←TurnPair.bar_cross]
  exact (CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit u p) true)).2

private theorem gap_stock (hk : 0<k) :
    2*stock k*k≤stock k*stock k-1 := by
  unfold stock
  rw [distributeLeft,Int.one_mul,Int.sub_eq_add_neg,asc,asc,inverse,Int.add_zero]
  rw [timesComm (2*k),slide 2, switch (2*k+1) 2]
  have h := orderJoin (refl (2*((2*k+1)*k))) (weak (mulPos (positive 1) hk))
  rw [Int.add_zero] at h
  exact h

theorem tilt_gain (u : UnitVertex U) (a : UnitVertex A)
    (hk : 0<k) (ha : hit k U A) (hp : hit k U P)
    (ap : 0≤det A.num P.num) : hit (effort k) (ahead k A) P := by
  have pos := positive_hit hk ha
  have s : 0<stock k := orderJoin (weak (mulPos (positive 1) hk)) (refl _)
  have t : 0<2*stock k := mulPos (positive 1) s
  have low : k≤2*stock k := by
    have p := orderJoin (enough hk (positive 1)) (weak (positive 0))
    rw [Int.add_zero] at p
    exact tri p (enough s (positive 1))
  have cross := tri (det_upper (normal_unit a) u) (by
    change A.den*U.den ≤ k*det U.num A.num
    rw [timesComm A.den]
    exact ha)
  have leading := tri (scale t cross) (by
    rw [←slide]
    exact rightScale pos (gap_stock hk))
  have j := CircleChart.scale0 ap leading
  rw [timesComm, timesComm (det A.num P.num)] at j
  have g := orderJoin j (refl (2*stock k*det (normal A).num P.num*det U.num A.num))
  rw [slide (2*stock k),slide (2*stock k),←distribute,plucker,slide (stock k*stock k-1),
      timesComm (det U.num A.num),←slide (stock k*stock k-1),←slide (2*stock k) (det (normal A).num P.num),←distributeLeft,normal_dot,normal_dot,←rotated,
      show dot A A=A.den*A.den from a] at g
  have r := rightScale (mulPos A.pos P.pos) (det_upper u a)
  have v := scale (mulPos A.pos A.pos) (enlarge_hit hk low hp)
  have f : U.den*A.den*(A.den*P.den)≤2*stock k*(A.den*A.den*det U.num P.num) := by
    rw [switch (2*stock k)]
    apply tri _ v
    · simp only [slide,timesComm,switch];exact refl _

  have z := tri (tri r f) g
  rw [timesComm _ (det U.num A.num)] at z
  have w := unscale pos z
  change effort k*A.den*P.den≤_
  rw [slide]
  exact scale (effort_pos k) w

def pivot (n : Nat) (k : Int) (F : Nat → Vertex) := ahead k (F (first F n))

theorem pivot_unit (p : ∀ i, i≤n → UnitVertex (F i)) (k : Int) :
    UnitVertex (pivot n k F) := RealTurn.unit (twist_unit k) (p _ (first_le F n))

theorem pivot_gain (u : UnitVertex U) (p : ∀ i, i≤n → UnitVertex (F i))
    (hk : 0<k) (h : ∀ j, j≤n → hit k U (F j)) :
    ∀ j, j≤n → hit (effort k) (pivot n k F) (F j) :=
  fun j l => tilt_gain u (p _ (first_le F n)) hk (h _ (first_le F n)) (h _ l)
    (first_min (fun i e => positive_hit hk (h i e)) j l)

#print axioms scan_trans
#print axioms first_le
#print axioms first_min
#print axioms tilt_gain
#print axioms pivot_unit
#print axioms pivot_gain
end TurnFlux
