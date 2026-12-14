import TurnHelly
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


variable {O : Vertex} {R : Site} {b c : Nat}

def SpanHit (k : Int) (A B : Vertex) :=
  ∃ U, UnitVertex U ∧ hit k U A ∧ hit k U B

def AllPairs (n : Nat) (k : Int) (F : Nat → Vertex) :=
  ∀ i, i≤n → ∀ j, j≤n → SpanHit k (F i) (F j)

theorem hit_strict (hk : 0<k) (w : hit k A B) :
    0<det A.num B.num := reflectPos hk (tri (mulPos A.pos B.pos) w)

private theorem upper_det (p : UnitVertex P) (q : UnitVertex Q) :
    det P.num Q.num≤P.den*Q.den := by
  have u := (RealTurn.bar_sample (RealTurn.fix p (positive 0))).1
  rw [←TurnPair.bar_cross]
  exact (CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit u q) true)).2

theorem exposed (u : UnitVertex U) (hk : 0<k) (x : hit k U A)
    (y : ¬ 0<det U.num B.num) (ab : 0≤det A.num B.num) (f : SpanHit k A B) :
    hit (k*k) A B := by
  obtain ⟨V,v,p,q⟩ := f
  have b := negOrder (order y)
  rw [Int.neg_zero] at b
  have z := scale (hit_strict hk p) b
  rw [Int.mul_zero,timesNeg,timesComm,←timesNeg,←reverse] at z
  have g := orderJoin (refl (det U.num A.num*det V.num B.num)) z
  rw [Int.add_zero,plucker] at g
  have w := tri (rightScale (mulPos V.pos B.pos) x)
    (scale (tri (mulPos U.pos A.pos) x) q)
  have t : (U.den*V.den)*(A.den*B.den)≤k*k*(det U.num A.num*det V.num B.num) := by
    simp only [timesComm,slide,switch] at w ⊢
    exact w
  have l := CircleChart.scale0 ab (upper_det u v)
  rw [timesComm,timesComm (det A.num B.num)] at l
  have r := tri t (scale (mulPos hk hk) (tri g l))
  rw [switch (k*k)] at r
  exact unscale (mulPos U.pos V.pos) r

theorem first_gain (hk : 0<k) (x : SpanHit k A B) (z : SpanHit k P A)
    (ab : 0≤det A.num B.num) (bp : 0≤det B.num P.num) (pa : ¬0≤det A.num P.num) :
    hit (k*k) A B := by
  obtain ⟨U,u,p,a⟩ := z
  exact exposed u hk a (fun r => pa (scan_trans (hit_strict hk a) r (hit_strict hk p) ab bp)) ab x

private theorem strict_flip (h : 0<det A.num P.num) : ¬0≤det P.num A.num := by
  intro v
  rw [reverse] at v
  have t := negOrder v
  rw [Int.neg_neg,Int.neg_zero] at t
  exact noLt t h

theorem cycle_gain (hk : 0<k) (x : SpanHit k A B) (y : SpanHit k B P) (z : SpanHit k P A)
    (ab : 0≤det A.num B.num) (bp : 0≤det B.num P.num) (pa : ¬0≤det A.num P.num) :
    hit (k*k) A B ∧ hit (k*k) B P ∧ hit (k*k) P A := by
  have h := negOrder (order (fun u => pa (weak u)))
  rw [Int.neg_zero,←reverse] at h
  have f := first_gain hk x z ab bp pa
  have g := first_gain hk y x bp h (strict_flip (hit_strict (mulPos hk hk) f))
  exact ⟨f,g,first_gain hk z y h ab (strict_flip (hit_strict (mulPos hk hk) g))⟩

theorem budget_sq (hk : 0<k) : k*k≤effort k := by
  have w := orderJoin (enough hk (positive 1)) (weak (positive 0))
  rw [Int.add_zero] at w
  have t := tri (scale hk w) (rightScale (tri hk w) w)
  have g := orderJoin t (weak (positive 0))
  rw [Int.add_zero] at g
  exact g

def Circuit (k : Int) (A B P : Vertex) := hit k A B ∧ hit k B P ∧ hit k P A

theorem robust (hk : 0<k) (x : SpanHit k A B) (y : SpanHit k B P) (z : SpanHit k P A)
    (ab : 0≤det A.num B.num) (bp : 0≤det B.num P.num) (pa : ¬0≤det A.num P.num) :
    Circuit (effort k) A B P := by
  obtain ⟨a,b,c⟩ := cycle_gain hk x y z ab bp pa
  exact ⟨enlarge_hit (mulPos hk hk) (budget_sq hk) a,
         enlarge_hit (mulPos hk hk) (budget_sq hk) b,
         enlarge_hit (mulPos hk hk) (budget_sq hk) c⟩

#print axioms hit_strict
#print axioms exposed
#print axioms first_gain
#print axioms cycle_gain
#print axioms budget_sq
#print axioms robust
end TurnFlux
