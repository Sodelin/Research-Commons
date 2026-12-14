import TurnPair
set_option autoImplicit false
namespace TurnPair
open SignedOrderCore PairArithmetic
open CircleChart (sq sqGap Vertex Coincide UnitVertex nn)
variable {a b c d : Int} {p q r s : Raw}

def read (p : Raw) (h : 0<norm p) : Vertex := ⟨compose p p,norm p,h⟩

def product (A B : Vertex) : Vertex :=
  ⟨compose A.num B.num,A.den*B.den,mulPos A.pos B.pos⟩

theorem unit (h : 0<norm p) : UnitVertex (read p h) :=
  norm_compose p p

theorem multiply (h : 0<norm p) (g : 0<norm q) :
    read (compose p q) (by rw [norm_compose];exact mulPos h g) =
    product (read p h) (read q g) := by
  unfold read product
  congr 1
  · exact interchange p q p q
  exact norm_compose p q

private theorem sub (p q r : Raw) :
    subtract (compose p q) (compose p r) = compose p (subtract q r) := by
  dsimp only [subtract,compose]
  rw [timesSub,timesSub,timesSub,timesSub,subJoin]
  congr 1
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,shuffle,Int.sub_eq_add_neg (a:=_ - _),Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum]

theorem vector (p q : Raw) :
    subtract (compose (compose q q) (real (norm p))) (compose (compose p p) (real (norm q))) =
    compose (compose p q) (0,2*det p q) := by
  have f : subtract (compose (bar p) q) (compose p (bar q))=(0,2*det p q) := by
    dsimp only [subtract,bar,compose,det]
    rw [timesComm (-p.2),timesNeg,timesComm q.2 p.2,timesNeg,diag,
        timesComm (-p.2),timesNeg,timesComm q.1 p.2,timesNeg,Int.sub_eq_add_neg,
        flipSum,Int.neg_neg,
        show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
    rfl
  rw [←norm_form,←norm_form,symm (compose q q),interchange p (bar p) q q,interchange p p q (bar q),sub,f]

theorem chord (h : 0<norm p) (g : 0<norm q) :
    sqGap (read q g).num (read p h).num (read q g).den (read p h).den =
      4*sq (det p q)*(norm p*norm q) := by
  have t := congrArg norm (vector p q)
  rw [stock,stock,norm_compose (compose p q),norm_compose p q] at t
  have w : norm (0,2*det p q) = 4*sq (det p q) := by
    dsimp only [norm,sq]
    rw [zeroTimes,comm 0,Int.add_zero,CircleChart.mix,show (2:Int)*2=4 from rfl]
  rw [w,timesComm (norm p*norm q)] at t
  exact t

private theorem subeq (h : a-b=0) : a=b := by
  have t := congrArg (fun x => x+b) h
  dsimp only at t
  rw [Int.sub_eq_add_neg,asc,comm (-b),PairArithmetic.inverse,Int.add_zero,comm 0,Int.add_zero] at t
  exact t

private theorem zero_sq (e : a*a ≤ 0) : a=0 := by
  by_cases h : a=0
  · exact h
  have p := (valid (a,0)).mpr (fun z => h (congrArg Prod.fst z))
  change 0<a*a+0*0 at p
  rw [zeroTimes,Int.add_zero] at p
  exact False.elim (noLt e p)

theorem faithful (h : 0<norm p) (g : 0<norm q) :
    Coincide (read p h) (read q g) ↔ Same p q := by
  have w := vector p q
  rw [stock,stock] at w
  constructor
  · intro a
    have b := chord h g
    rw [sqGap,←a.1,←a.2,diag,diag,sq,zeroTimes,Int.add_zero] at b
    apply (cross _ _).mpr
    apply zero_sq
    apply unscale (show (0:Int)<4 from positive 3)
    apply unscale (mulPos h g)
    rw [Int.mul_zero,Int.mul_zero,timesComm]
    exact b ▸ refl _
  intro a
  rw [(cross _ _).mp a,Int.mul_zero] at w
  have t (r : Raw) : compose r (0,0)=(0,0) := by
    dsimp only [compose]
    rw [Int.mul_zero,Int.mul_zero,diag,Int.add_zero]
  rw [t] at w
  exact ⟨(subeq (congrArg Prod.fst w)).symm,(subeq (congrArg Prod.snd w)).symm⟩

#print axioms unit
#print axioms multiply
#print axioms vector
#print axioms chord
#print axioms faithful
end TurnPair
