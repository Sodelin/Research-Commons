import CircleRecode
set_option autoImplicit false
namespace TurnPair
open SignedOrderCore PairArithmetic
open CircleChart (sq sqGap Vertex Coincide UnitVertex nn)
abbrev Raw := Int × Int

def norm (p : Raw) := sq p.1+sq p.2
def compose (p q : Raw) : Raw :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1)
def bar (p : Raw) : Raw := (p.1,-p.2)
def det (p q : Raw) := p.1*q.2-p.2*q.1
def Same (p q : Raw) := p.1*q.2=p.2*q.1
def real (x : Int) : Raw := (x,0)
def subtract (p q : Raw) : Raw := (p.1-q.1,p.2-q.2)

variable {a b c d : Int} {p q r s : Raw}

private theorem nt (x y : Int) : (-x)*y= -(x*y) := by rw [timesComm,timesNeg,timesComm]
private theorem add0 (x : Int) : 0+x=x := by rw [comm,Int.add_zero]
private theorem sub0 (x : Int) : x-0=x := by rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
private theorem minus (a b c : Int) : a-(b-c)=a+c-b := by
  rw [Int.sub_eq_add_neg,diff,Int.sub_eq_add_neg,←asc];rfl

theorem symm (p q : Raw) : compose p q = compose q p := by
  dsimp only [compose]
  rw [timesComm p.1 q.1,timesComm p.2 q.2,timesComm p.1 q.2,timesComm p.2 q.1,comm]

theorem assoc (p q r : Raw) : compose (compose p q) r=compose p (compose q r) := by
  dsimp only [compose]
  rw [subTimes,distributeLeft,subTimes,distributeLeft,timesSub,distribute,distribute,timesSub]
  rw [slide,slide,slide,slide,slide,slide,slide,slide]
  congr 1
  · rw [Int.sub_eq_add_neg,flipSum,Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.sub_eq_add_neg,
      asc,asc,comm (-(p.2*(q.2*r.1))),asc]
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,asc,comm (-(p.2*(q.2*r.2))),asc,asc]

theorem interchange (p q r s : Raw) :
    compose (compose p q) (compose r s)=compose (compose p r) (compose q s) := by
  rw [assoc,←assoc q,symm q r,assoc r,←assoc]

theorem bar_mul (p q : Raw) : bar (compose p q)=compose (bar p) (bar q) := by
  dsimp only [bar,compose]
  rw [nt,timesNeg,Int.neg_neg,timesNeg,nt,flipSum]

theorem norm_form (p : Raw) : compose p (bar p)=real (norm p) := by
  dsimp only [compose,bar,real,norm,sq]
  rw [timesNeg,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,timesComm p.2 p.1,comm (-(p.1*p.2)),inverse]

theorem stock (p : Raw) (d : Int) : compose p (real d)=(p.1*d,p.2*d) := by
  dsimp only [compose,real]
  rw [Int.mul_zero,Int.mul_zero,sub0,add0]

theorem norm_compose (p q : Raw) : norm (compose p q)=norm p*norm q := by
  have e := norm_form (compose p q)
  rw [bar_mul,interchange,norm_form,norm_form,stock] at e
  exact congrArg Prod.fst e.symm

private theorem sq_pos (e : a≠0) : 0<sq a := by
  by_cases h : 0<a
  · exact mulPos h h
  have g : a<0 := by
    by_cases f : a<0
    · exact f
    exact False.elim (e (anti (order h) (order f)))
  have t := (gap _ _).mp g
  rw [Int.sub_eq_add_neg,add0] at t
  have v := mulPos t t
  rw [nt,timesNeg,Int.neg_neg] at v
  exact v

theorem valid (p : Raw) : 0<norm p ↔ p≠(0,0) := by
  constructor
  · rintro e rfl
    exact noLt (refl 0) e
  intro e
  by_cases h : p.1=0
  · have g : p.2≠0 := fun q => e (Prod.ext h q)
    unfold norm
    rw [h,sq,zeroTimes,add0]
    exact sq_pos g
  have f := orderJoin (refl (sq p.1)) (nn p.2)
  rw [Int.add_zero] at f
  exact tri (sq_pos h) f

theorem nonzero (a : p≠(0,0)) (b : q≠(0,0)) : compose p q≠(0,0) :=
  (valid _).mp (by rw [norm_compose]; exact mulPos ((valid _).mpr a) ((valid _).mpr b))

theorem cross (p q : Raw) : Same p q ↔ det p q=0 := by
  constructor
  · intro g
    rw [det,g,diag]
  intro h
  have v := congrArg (fun x => x+p.2*q.1) h
  dsimp only [det] at v
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero,add0] at v
  exact v

theorem bar_cross (p q : Raw) : (compose (bar p) q).2=det p q := by
  dsimp only [bar,compose,det]
  rw [nt];rfl

theorem congruent (a : Same p q) (b : Same r s) : Same (compose p r) (compose q s) := by
  apply (cross _ _).mpr
  rw [←bar_cross,bar_mul,interchange]
  change (compose (bar p) q).1 * (compose (bar r) s).2 +
      (compose (bar p) q).2 * (compose (bar r) s).1 = 0
  rw [bar_cross,bar_cross,(cross _ _).mp a,(cross _ _).mp b,Int.mul_zero,zeroTimes,Int.add_zero]


theorem unchanged (p : Raw) (t : Int) : Same p (compose p (real t)) := by
  rw [stock]
  exact switch _ _ _

theorem symmetric (e : Same p q) : Same q p := by
  unfold Same
  rw [timesComm q.1,timesComm q.2]
  exact e.symm

private theorem cancel (p : 0<d) (h : a*d=b*d) : a=b := by
  rw [timesComm _ d,timesComm _ d] at h
  exact anti (unscale p (h ▸ refl _)) (unscale p (h ▸ refl _))

theorem chain (e : Same p q) (g : Same q r) (h : 0<norm q) : Same p r := by
  have u := congruent e g
  rw [symm q r] at u
  apply (cross _ _).mpr
  have f := (cross _ _).mp u
  rw [←bar_cross,bar_mul,interchange,symm (bar q),norm_form,stock] at f
  rw [←bar_cross]
  exact cancel h (f.trans (zeroTimes _).symm)

theorem inverse (p : Raw) : Same (compose p (bar p)) (real 1) := by
  rw [norm_form]
  dsimp only [Same,real]
  rw [Int.mul_zero,zeroTimes]

theorem identity (p : Raw) : compose p (real 1) = p := by
  rw [stock,timesComm _ 1,timesComm _ 1,Int.one_mul,Int.one_mul]

theorem proportional (h : 0<norm p) (g : 0<norm q) :
    Same p q ↔ ∃ u v : Int, u≠0 ∧ v≠0 ∧ compose p (real u)=compose q (real v) := by
  constructor
  · intro e
    let u := (compose (bar p) q).1
    have f : compose (bar p) q=real u := Prod.ext rfl ((bar_cross p q).trans ((cross _ _).mp e))
    have r : compose p (real u)=compose q (real (norm p)) := by
      rw [←f,←assoc,norm_form,symm]
    refine ⟨u,norm p,?_,fun z => noLt (refl _) (show (0:Int)<0 from z ▸ h),r⟩
    intro t
    rw [t,stock,Int.mul_zero,Int.mul_zero] at r
    exact nonzero ((valid _).mp g) (show real (norm p)≠(0,0) from fun z =>
      noLt (refl _) (show (0:Int)<0 from (show norm p=0 from congrArg Prod.fst z) ▸ h)) r.symm
  rintro ⟨u,v,_,z,f⟩
  have a := unchanged p u
  rw [f] at a
  have m := (valid (compose q (real v))).mpr
  exact chain a (symmetric (unchanged q v)) (m (nonzero ((valid _).mp g)
    (fun e => z (congrArg Prod.fst e))))

#print axioms unchanged
#print axioms chain
#print axioms inverse
#print axioms identity
#print axioms proportional
#print axioms assoc
#print axioms symm
#print axioms norm_form
#print axioms norm_compose
#print axioms valid
#print axioms nonzero
#print axioms congruent
end TurnPair
