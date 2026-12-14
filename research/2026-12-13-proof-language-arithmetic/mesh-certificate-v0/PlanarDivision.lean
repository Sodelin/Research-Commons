import PlanarAlgebra
set_option autoImplicit false
namespace PlanarAlgebra
open SignedOrderCore PairArithmetic
open PlanarFTC (Vector)
open AdjacentSplice (Same)
variable {z w v u : Vector} {s a b c d e f t : Int}

private theorem nt (a b : Int) : (-a)*b= -(a*b) := by
  rw [timesComm,timesNeg,timesComm]

private theorem cancel (p : 0<d) (h : a*d=b*d) : a=b := by
  rw [timesComm _ d,timesComm _ d] at h
  exact anti (unscale p (h ▸ refl _)) (unscale p (h ▸ refl _))

private theorem ne (p : 0<d) : d≠0 :=
  fun e => noLt (refl 0) (e ▸ p)

private theorem square (h : a≠0) : 0<a*a := by
  by_cases p : 0<a
  · exact mulPos p p
  have q : a<0 := by
    by_cases g : a<0
    · exact g
    exact False.elim (h (anti (order p) (order g)))
  have r := (gap _ _).mp q
  rw [Int.sub_eq_add_neg,comm,Int.add_zero] at r
  have g := mulPos r r
  rw [nt,timesNeg,Int.neg_neg] at g
  exact g


private theorem remove (p : d≠0) (h : d*a=d*b) : a=b := by
  have e := congrArg (fun r => d*r) h
  dsimp only at e
  rw [←slide,←slide,timesComm _ a,timesComm _ b] at e
  exact cancel (square p) e

theorem stockEq : EqV z w ↔
    A z*D w=A w*D z ∧ B z*D w=B w*D z := by
  dsimp only [EqV,Same,A,B,D]
  constructor
  · rintro ⟨e,f⟩
    have p := congrArg (fun x => x*(z.2.d*w.2.d)) e
    have q := congrArg (fun x => x*(z.1.d*w.1.d)) f
    dsimp only at p q
    simp only [slide,switch,timesComm] at p q ⊢
    exact ⟨p,q⟩
  rintro ⟨p,q⟩
  constructor
  · apply cancel (mulPos z.2.pos w.2.pos)
    simp only [slide,switch,timesComm] at p ⊢
    exact p
  apply cancel (mulPos z.1.pos w.1.pos)
  simp only [slide,switch,timesComm] at q ⊢
  exact q

private theorem solved : EqV (mul s z w) v ↔
    R s (A z) (B z) (A w) (B w)*D v=A v*(D z*D w) ∧
    I (A z) (B z) (A w) (B w)*D v=B v*(D z*D w) := by
  dsimp only [EqV,Same,mul,pack]
  unfold A B D
  constructor
  · rintro ⟨e,f⟩
    have p := congrArg (fun x => x*v.2.d) e
    have q := congrArg (fun x => x*v.1.d) f
    dsimp only at p q
    simp only [slide,switch,timesComm] at p q ⊢
    exact ⟨p,q⟩
  rintro ⟨p,q⟩
  constructor
  · apply cancel v.2.pos
    simp only [slide,switch,timesComm] at p ⊢
    exact p
  apply cancel v.1.pos
  simp only [slide,switch,timesComm] at q ⊢
  exact q

def C (s a b x y : Int) := a*x-(s*b)*y
def E (a b x y : Int) := a*y-b*x

private theorem eliminate (h : EqV (mul s z w) v) :
    norm s z*A w*D v=C s (A z) (B z) (A v) (B v)*(D z*D w) ∧
    norm s z*B w*D v=E (A z) (B z) (A v) (B v)*(D z*D w) := by
  obtain ⟨p,q⟩ := solved.mp h
  unfold norm C E
  constructor
  · rw [left_elim,subTimes,slide,slide _ (I _ _ _ _),p,q,subTimes];apply anti <;> simp only [slide] <;> exact refl _
  rw [right_elim,subTimes,slide,slide _ (R _ _ _ _ _),p,q,subTimes,slide,slide]

theorem unique (p : norm s z≠0) (r : EqV (mul s z w) v)
    (q : EqV (mul s z u) v) : EqV w u := by
  obtain ⟨e,f⟩ := eliminate r
  obtain ⟨i,j⟩ := eliminate q
  apply stockEq.mpr
  constructor
  · apply remove p
    apply cancel (stock v)
    have h := congrArg (fun x => x*D u) e
    have g := congrArg (fun x => x*D w) i
    dsimp only at h g
    simp only [slide,switch,timesComm] at h g ⊢
    exact h.trans g.symm
  apply remove p
  apply cancel (stock v)
  have h := congrArg (fun x => x*D u) f
  have g := congrArg (fun x => x*D w) j
  dsimp only at h g
  simp only [slide,switch,timesComm] at h g ⊢
  exact h.trans g.symm
#print axioms stockEq
#print axioms unique

theorem build (s a b c e : Int) :
    R s a b (C s a b c e) (E a b c e)=det s a b*c ∧
    I a b (C s a b c e) (E a b c e)=det s a b*e := by
  have h := left_elim s a (-b) c e
  have g := right_elim s a (-b) c e
  unfold R I det at h g
  rw [timesNeg,timesNeg,nt,Int.neg_neg,nt,nt,nt,Int.sub_eq_add_neg (a:=a*(_+_)),
    Int.neg_neg,comm (-(b*c))] at h
  rw [timesNeg,timesNeg,nt,Int.neg_neg,nt,nt,nt,Int.sub_eq_add_neg (a:=a*(_+_)),
    Int.neg_neg,comm (-(b*c)),comm (a*(_+_))] at g
  exact ⟨h.symm,g.symm⟩

def quotient (s : Int) (z v : Vector) (p : norm s z ≠ 0) : Vector :=
  pack (C s (A z) (B z) (A v) (B v)*(D z*norm s z))
    (E (A z) (B z) (A v) (B v)*(D z*norm s z)) _
    (mulPos (stock v) (square p))

theorem solution (p : norm s z≠0) (v : Vector) : EqV (mul s z (quotient s z v p)) v := by
  apply solved.mpr
  let t := D z*norm s z
  let f := D v*(norm s z*norm s z)
  let c := C s (A z) (B z) (A v) (B v)
  let e := E (A z) (B z) (A v) (B v)
  have h : R s (A z) (B z) c e=norm s z*A v ∧ I (A z) (B z) c e=norm s z*B v :=
    build _ _ _ _ _
  change R s (A z) (B z) ((c*t)*f) ((e*t)*f)*D v=A v*(D z*(f*f)) ∧
    I (A z) (B z) ((c*t)*f) ((e*t)*f)*D v=B v*(D z*(f*f))
  have aux (x : Int) : norm s z*x*(t*f)*D v=x*(D z*(f*f)) := by
    unfold t f
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  rw [slide c,slide e]
  unfold R I at h ⊢
  constructor
  · rw [←slide _ c,←slide _ e,←distributeLeft,h.1,aux]
  rw [←slide _ c,←slide _ e,←distributeLeft,h.2,aux]

def Divisible (s : Int) (z : Vector) :=
  ∀ v, ∃ w, EqV (mul s z w) v ∧ ∀ u, EqV (mul s z u) v → EqV w u

theorem universal : Divisible s z ↔ norm s z≠0 := by
  constructor
  · intro h
    obtain ⟨_,w,_⟩ := h one
    exact necessary w
  intro p v
  exact ⟨_,solution p v,fun _ => unique p (solution p v)⟩

#print axioms solved
#print axioms eliminate
#print axioms build
#print axioms solution
#print axioms universal

theorem divide_complex : Divisible (-1) z ↔ ¬EqV z zero :=
  universal.trans (not_congr complex_zero)
theorem divide_split : Divisible 1 z ↔ ¬Same z.1 z.2 ∧ ¬Same z.1 (OrientedCut.neg z.2) :=
  universal.trans (criterion.symm.trans split)
#print axioms divide_complex
#print axioms divide_split
end PlanarAlgebra
