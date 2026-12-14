import TurnAdaptive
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
private theorem norm_det (p : UnitVertex P) (q : UnitVertex Q) : det P.num Q.num≤P.den*Q.den := by
  have u := (RealTurn.bar_sample (RealTurn.fix p (positive 0))).1
  have f := CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit u q) true)
  rw [←TurnPair.bar_cross]
  exact f.2

theorem enlarge_hit (hm : 0<m) (l : m≤k) (h : hit m A B) : hit k A B :=
  tri h (rightScale (reflectPos hm (tri (mulPos A.pos B.pos) h)) l)

private theorem conclude (u : UnitVertex U) (v : UnitVertex V)
    (h : (U.den*V.den)*(A.den*B.den)≤det U.num V.num * (k*det A.num B.num)) :
    good k A B := by
  have f : 0<det U.num V.num * (k*det A.num B.num) :=
    tri (mulPos (mulPos U.pos V.pos) (mulPos A.pos B.pos)) h
  by_cases r : 0<k*det A.num B.num
  · exact .inl (unscale (mulPos U.pos V.pos) (tri h (rightScale r (norm_det u v))))
  have t := negOrder (order r)
  rw [Int.neg_zero] at t
  have b : 0<k*det B.num A.num := by
    rw [reverse,timesNeg]
    by_cases l : 0< -(k*det A.num B.num)
    · exact l
    have z := anti (order l) t
    have g := congrArg Neg.neg z
    rw [Int.neg_neg,Int.neg_zero] at g
    rw [g,Int.mul_zero] at f
    exact False.elim (noLt (refl _) f)
  right
  apply unscale (mulPos V.pos U.pos)
  apply tri _ (rightScale b (norm_det v u))
  rw [timesComm V.den,timesComm B.den,reverse,reverse A.num B.num,timesNeg,timesNeg,
      timesComm (-_),timesNeg,Int.neg_neg,timesComm (k*_)]
  exact h

private theorem product_bound
    (x : hit k U A) (y : hit m V B) :
    (U.den*V.den)*(A.den*B.den)≤k*m*(det U.num A.num*det V.num B.num) := by
  have w := tri (rightScale (mulPos V.pos B.pos) x)
    (scale (tri (mulPos U.pos A.pos) x) y)
  simp only [timesComm,slide,switch] at w ⊢
  exact w

private theorem paired (u : UnitVertex U) (v : UnitVertex V) (hk : 0<k) (hm : 0<m)
    (x : hit k U A) (y : hit k B U) (p : hit m V A) (q : hit m V B) :
    good (k*m) A B := by
  have t := product_bound x q
  have b := reflectPos hk (tri (mulPos B.pos U.pos) y)
  have a := reflectPos hm (tri (mulPos V.pos A.pos) p)
  have z := weak (mulPos b a)
  rw [reverse U.num B.num,reverse A.num V.num,timesNeg,timesComm (-_),timesNeg,
      Int.neg_neg,timesComm] at z
  have g := orderJoin (refl (det U.num A.num*det V.num B.num)) z
  rw [Int.add_zero,plucker] at g
  have f := tri t (scale (mulPos hk hm) g)
  rw [switch (k*m)] at f
  exact conclude u v f

def antipode (V : Vertex) : Vertex := ⟨(-V.num.1,-V.num.2),V.den,V.pos⟩

theorem antipode_unit (v : UnitVertex V) : UnitVertex (antipode V) := by
  have t (x : Int) : (-x)*(-x)=x*x := by
    rw [timesNeg,timesComm,timesNeg,Int.neg_neg]
  change (-V.num.1)*(-V.num.1)+(-V.num.2)*(-V.num.2)=_
  rw [t,t]
  exact v

theorem antipode_hit (h : hit k A V) : hit k (antipode V) A := by
  have e : det (antipode V).num A.num=det A.num V.num := by
    dsimp only [det,antipode]
    rw [timesComm (-_),timesComm (-_),timesNeg,timesNeg,
      Int.sub_eq_add_neg,Int.neg_neg,comm]
    rfl
  rw [hit,e]
  change V.den*A.den≤_
  rw [timesComm]
  exact h

private theorem equal_mark (hk : 0<k) (x : hit k U A) : mark U A=true :=
  decide_eq_true (reflectPos hk (tri (mulPos U.pos A.pos) x))
private theorem reverse_mark (hk : 0<k) (x : hit k A U) : mark U A=false := by
  have z := reflectPos hk (tri (mulPos A.pos U.pos) x)
  rw [reverse] at z
  have q := negOrder (weak z)
  rw [Int.neg_zero,Int.neg_neg] at q
  exact decide_eq_false (noLt q)

theorem patch_det (u : UnitVertex U) (v : UnitVertex V) (hk : 0<k) (hm : 0<m)
    (x : good k U A) (y : good k U B)
    (p : (hit m V A ∧ hit m V B) ∨ (hit m A V ∧ hit m B V)) :
    mark U A=mark U B ∨ good (k*m) A B := by
  have f {Z : Vertex} (z : UnitVertex Z) (a : hit m Z A) (b : hit m Z B) :
      mark U A=mark U B ∨ good (k*m) A B := by
    rcases x with x|x <;> rcases y with y|y
    · exact .inl ((equal_mark hk x).trans (equal_mark hk y).symm)
    · exact .inr (paired u z hk hm x y a b)
    · exact .inr (Or.symm (paired u z hk hm y x b a))
    exact .inl ((reverse_mark hk x).trans (reverse_mark hk y).symm)
  rcases p with p|p
  · exact f v p.1 p.2
  exact f (antipode_unit v) (antipode_hit p.1) (antipode_hit p.2)

#print axioms enlarge_hit
#print axioms antipode_unit
#print axioms antipode_hit
#print axioms patch_det
end TurnFlux
