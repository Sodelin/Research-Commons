import TurnFlux
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

def hit (k : Int) (P A : Vertex) := P.den*A.den ≤ k*det P.num A.num
def good (k : Int) (P A : Vertex) := hit k P A ∨ hit k A P

theorem realize (hk : 0<k) (s : Sample (precision k) S P) (t : Sample (precision k) T A)
    (e : hit k P A) : Positive S T := by
  refine ⟨k,hk,_,_,_,_,s.2.1,s.2.2,t.2.1,t.2.2,?_⟩
  change P.den*A.den*(P.den*A.den)≤k*(_*(P.den*A.den)-_*(P.den*A.den))
  rw [←subTimes,←slide k]
  exact rightScale (mulPos P.pos A.pos) e

theorem side (hk : 0<k) (p : UnitVertex P) (t : Sample (precision k) T A)
    (e : good k P A) : ∃ i, Side (embed P) T i := by
  have f := RealTurn.fix p (ChartOrder.prec hk)
  rcases e with h|h
  · exact ⟨true,realize hk f t h⟩
  exact ⟨false,realize hk t f h⟩

private theorem boundMul (hy : 0<y) (r : -x≤a) (s : a≤x)
    (f : b≤y) (g : -b≤y) : a*b≤x*y := by
  by_cases h : 0<a
  · exact tri (scale h f) (rightScale hy s)
  have w := negOrder (order h)
  have z := negOrder r
  rw [Int.neg_neg] at z
  rw [Int.neg_zero] at w
  have t := tri (CircleChart.scale0 w g) (rightScale hy z)
  rw [timesNeg,timesComm (-a),timesNeg,Int.neg_neg,timesComm] at t
  exact t

def perp (A : Vertex) : Raw := (A.num.2,-A.num.1)

private theorem perpId (a : UnitVertex A) : det (perp A) A.num=A.den*A.den := by
  dsimp only [perp,det]
  rw [timesComm (-_),timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact a

private theorem perpUnit (a : UnitVertex A) :
    UnitVertex ⟨perp A,A.den,A.pos⟩ := by
  change A.num.2*A.num.2+(-A.num.1)*(-A.num.1)=_
  rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg,comm]
  exact a

private theorem dotBound (a : UnitVertex A) (p : UnitVertex P) :
    -(A.den*P.den)≤det (perp A) P.num ∧ det (perp A) P.num≤A.den*P.den := by
  have u := (RealTurn.bar_sample (RealTurn.fix (perpUnit a) (positive 0))).1
  have f := CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit u p) true)
  rw [←TurnPair.bar_cross]
  exact f

private theorem tiny (h : ¬good k P A) :
    k*det P.num A.num≤P.den*A.den ∧ -(k*det P.num A.num)≤P.den*A.den := by
  have r : ¬A.den*P.den≤k*det A.num P.num := fun t => h (.inr t)
  rw [timesComm A.den,reverse,timesNeg] at r
  exact ⟨order (fun e => h (.inl (weak e))),order (fun e => r (weak e))⟩

/-- The signed separation of a pair of reference directions must exceed
twice the snapshot determinant threshold. No global sign split. -/
def apart (k : Int) (P Q : Vertex) :=
  P.den*Q.den+P.den*Q.den < k*det P.num Q.num

theorem separated (p : UnitVertex P) (q : UnitVertex Q) (a : UnitVertex A)
    (e : apart k P Q) : good k P A ∨ good k Q A := by
  by_cases hp : P.den*A.den≤k*det P.num A.num
  · exact .inl (.inl hp)
  by_cases hp' : A.den*P.den≤k*det A.num P.num
  · exact .inl (.inr hp')
  by_cases hq : Q.den*A.den≤k*det Q.num A.num
  · exact .inr (.inl hq)
  by_cases hq' : A.den*Q.den≤k*det A.num Q.num
  · exact .inr (.inr hq')
  obtain ⟨f,g⟩ := tiny (k:=k) (P:=P) (A:=A) (fun u => u.elim hp hp')
  obtain ⟨j,l⟩ := tiny (k:=k) (P:=Q) (A:=A) (fun u => u.elim hq hq')
  have v := dotBound a p
  have w := dotBound a q
  have u := boundMul (mulPos Q.pos A.pos) v.1 v.2 l
    (show - -(k*det Q.num A.num)≤Q.den*A.den by rw [Int.neg_neg];exact j)
  have r := boundMul (mulPos P.pos A.pos) w.1 w.2 f g
  rw [←timesNeg,←reverse,switch _ k] at u
  rw [switch _ k] at r
  have b := orderJoin u r
  rw [←distribute,plucker,perpId a] at b
  have c := mulPos A.pos A.pos
  have h : (A.den*P.den)*(Q.den*A.den)+(A.den*Q.den)*(P.den*A.den) ≤
      A.den*A.den*(P.den*Q.den+P.den*Q.den) := by
    rw [distribute]
    simp only [timesComm,slide,switch]
    exact refl _
  rw [switch k] at b
  exact False.elim (noLt (unscale c (tri b h)) e)

#print axioms realize
#print axioms side
#print axioms separated
end TurnFlux
