import TurnOpen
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
open CutHost (Point less)
open CircleSigned (Snap)
open ModulusZone (Value)
open RelationalTail (Sep)
variable {X Y : Point} {r : Value}

def dot (P Q : Vertex) := P.num.1*Q.num.1+P.num.2*Q.num.2
def dx (P Q : Vertex) := P.num.1*Q.den + Q.num.1*P.den
def dy (P Q : Vertex) := P.num.2*Q.den + Q.num.2*P.den
def Far (k : Int) (P Q : Vertex) :=
  sq (P.den*Q.den) ≤ sq k*(sq (dx P Q)+sq (dy P Q))
private theorem sqmul (x y : Int) : sq (x*y)=sq x*sq y := CircleChart.mix x y x y
private theorem dbl (x : Int) : 2*x=x+x := by
  rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
private theorem plus (x y : Int) : sq (x+y)=sq x+sq y+(x*y+x*y) := by
  unfold sq
  rw [distributeLeft,distribute,distribute,timesComm y x,comm (x*y) (y*y),shuffle]
private theorem rearrange (a b c d : Int) : a*b*(c*d)=b*d*(a*c) := by
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

theorem gap_sum (p : UnitVertex P) (q : UnitVertex Q) :
    sq (dx P Q)+sq (dy P Q)=
      2*(P.den*Q.den)*(P.den*Q.den+dot P Q) := by
  unfold dx dy dot
  rw [plus,plus,shuffle,shuffle (sq _),sqmul,sqmul,sqmul,sqmul,
      ←distributeLeft,←distributeLeft,p,q,timesComm (sq Q.den),←sqmul,
      ←dbl (sq _),←dbl (P.num.1*_*_),←dbl (P.num.2*_*_),←distribute 2,
      rearrange P.num.1 Q.den,rearrange P.num.2 Q.den,timesComm Q.den P.den,
      ←distribute (P.den*Q.den),←distribute 2,slide 2,distribute (P.den*Q.den) (P.den*Q.den)]
  rfl

theorem norm_pair (p : UnitVertex P) (q : UnitVertex Q) :
    sq (dot P Q)+sq (det P.num Q.num)=sq (P.den*Q.den) := by
  have f := TurnPair.norm_compose (TurnPair.bar P.num) Q.num
  have t := (RealTurn.bar_sample (RealTurn.fix p (positive 0))).1
  change TurnPair.norm (TurnPair.bar P.num)=sq P.den at t
  change TurnPair.norm Q.num=sq Q.den at q
  have r : (TurnPair.compose (TurnPair.bar P.num) Q.num).1=dot P Q := by
    dsimp only [TurnPair.bar,TurnPair.compose,dot]
    rw [timesComm (-_),timesNeg,Int.sub_eq_add_neg,Int.neg_neg,timesComm Q.num.2]
  rw [t,q,TurnPair.norm,r,TurnPair.bar_cross,←sqmul] at f
  exact f

private theorem factor (h : sq x+sq y=sq a) :
    (a-x)*(a+x)=sq y := by
  rw [subTimes,distribute,distribute,timesComm a x,Int.sub_eq_add_neg,
    flipSum,←asc,asc (a*a),inverse,Int.add_zero]
  change sq a + -(sq x) = _
  rw [←h,comm (sq x) (sq y),asc,inverse,Int.add_zero]

private theorem cmp (ha : 0<a) (hx : 2*x≤a) (h : sq x+sq y=sq a)
    (g : sq a≤sq k*(2*a*(a+x))) :
    sq a ≤ sq (2*k*y) := by
  have e := orderJoin hx (refl (-(x+x)))
  rw [dbl,inverse,←dbl (x)] at e
  have v : a≤2*(a-x) := by
    have w := orderJoin (refl a) e
    rw [Int.add_zero,←asc,←dbl] at w
    rw [timesSub]
    exact w
  have z := rightScale (mulPos ha ha) v
  have r := tri z (scale (tri ha v) g)
  apply unscale ha
  have m : 2*(a-x)*(sq k*(2*a*(a+x)))=a*sq (2*k*y) := by
    rw [sqmul,sqmul,←factor h]
    apply anti <;> simp only [sq,slide,switch,timesComm] <;> exact refl _
  rw [m] at r
  exact r

theorem polar (p : UnitVertex P) (q : UnitVertex Q) (hk : 0<k) (f : Far k P Q) :
    P.den*Q.den≤2*dot P Q ∨ good (2*k) P Q := by
  by_cases t : 2*dot P Q<P.den*Q.den
  · unfold Far at f
    rw [gap_sum p q] at f
    have e := cmp (mulPos P.pos Q.pos) (weak t) (norm_pair p q) f
    right
    by_cases y : 0<det P.num Q.num
    · exact .inl (CircleChart.sq_le (weak (mulPos (mulPos (positive 1) hk) y)) e)
    have z := negOrder (order y)
    rw [Int.neg_zero] at z
    right
    rw [hit,timesComm Q.den,reverse]
    apply CircleChart.sq_le (CircleChart.nonneg (weak (mulPos (positive 1) hk)) z)
    rw [timesNeg]
    unfold sq
    rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg]
    exact e
  exact .inl (order t)

private theorem nth (ha : 0<a) (e : a≤k*x ∨ a≤k*(-x)) :
    sq a≤sq k*sq x := by
  have h {b : Int} (l : a≤b) : sq a≤sq b :=
    tri (scale ha l) (rightScale (tri ha l) l)
  rw [←sqmul]
  rcases e with t|t
  · exact h t
  rw [timesNeg] at t
  have z := h t
  unfold sq at z
  rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg] at z
  exact z

def Wide (k : Int) (a b : Value) := Sep k a b ∨ Sep k b a

private theorem component (P Q : Vertex) (i : Bool)
    (e : Wide k (RealTurn.coord i (antipode P)) (RealTurn.coord i Q)) :
    sq (P.den*Q.den) ≤ sq k*sq (if i then dy P Q else dx P Q) := by
  apply nth (mulPos P.pos Q.pos)
  have f (a b : Int) (u : P.den*Q.den≤k*(b*P.den-(-a)*Q.den) ∨
      Q.den*P.den≤k*((-a)*Q.den-b*P.den)) :
      P.den*Q.den≤k*(a*Q.den+b*P.den) ∨ P.den*Q.den≤k*(-(a*Q.den+b*P.den)) := by
    rcases u with h|h
    · rw [timesComm (-_),timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm,timesComm Q.den] at h
      exact .inl h
    rw [timesComm Q.den,timesComm (-_),timesNeg,timesComm Q.den,Int.sub_eq_add_neg,←flipSum] at h
    exact .inr h
  cases i
  · exact f P.num.1 Q.num.1 e
  exact f P.num.2 Q.num.2 e

theorem radius (i : Bool)
    (e : Wide k (RealTurn.coord i (antipode P)) (RealTurn.coord i Q)) : Far k P Q := by
  apply tri (component _ _ _ e)
  apply CircleChart.scale0 (CircleChart.nn k)
  cases i
  · have t := orderJoin (refl (sq (dx P Q))) (CircleChart.nn (dy P Q))
    rw [Int.add_zero] at t
    exact t
  have t := orderJoin (CircleChart.nn (dx P Q)) (refl (sq (dy P Q)))
  rw [comm 0,Int.add_zero] at t
  exact t

#print axioms gap_sum
#print axioms norm_pair
#print axioms polar
#print axioms radius
end TurnFlux
