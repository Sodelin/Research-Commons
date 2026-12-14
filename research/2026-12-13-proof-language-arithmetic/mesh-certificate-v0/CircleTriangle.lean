import CircleFull
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open EndpointMotion (add)
variable {a b c d u v r : Int}

private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
private theorem square {a : Int} (h : a≠0) : 0<a*a := by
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


theorem nn (a : Int) : 0≤a*a := by
  by_cases e : a=0
  · rw [e,zeroTimes];exact refl _
  exact weak (square e)




theorem nonneg {a b : Int} (e : 0≤a) (t : 0≤b) : 0≤a*b := by
  by_cases p : 0<a
  · have h := scale p t
    rw [Int.mul_zero] at h
    exact h
  rw [anti (order p) e,zeroTimes]
  exact refl _


theorem scale0 {a b c : Int} (p : 0≤a) (e : b≤c) : a*b≤a*c := by
  by_cases t : 0<a
  · exact scale t e
  rw [anti (order t) p,zeroTimes,zeroTimes]
  exact refl _


theorem sq_le (p : 0≤b) (e : sq a ≤ sq b) : a≤b := by
  apply order
  intro t
  have r := ltScale (weakStrict p t) t
  apply noLt e
  by_cases g : 0<b
  · have o := ltScale g t
    rw [timesComm _ a] at o
    exact tri o (weak r)
  have s := anti (order g) p
  rw [s,Int.mul_zero] at r
  unfold sq
  rw [s,zeroTimes]
  exact r

private theorem mulsq (a b : Int) : sq (a*b)=sq a*sq b := by
  unfold sq
  rw [slide,switch b a,←slide]
private theorem plusSq (x y : Int) : sq (x+y)=sq x+sq y+(x*y+x*y) := by
  unfold sq
  rw [distributeLeft,distribute,distribute,timesComm y x,comm (x*y) (y*y),shuffle]

theorem dot (a b c d : Int) :
    sq (a*c+b*d) ≤ (sq a+sq b)*(sq c+sq d) := by
  have minus (x y : Int) : sq (x-y)=sq x+sq y+ -(x*y+x*y) := by
    rw [Int.sub_eq_add_neg,plusSq,timesNeg,←flipSum]
    unfold sq
    rw [nt,timesNeg,Int.neg_neg]
  have same : a*c*(b*d)=a*d*(b*c) := by
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  have eq : sq (a*c+b*d)+sq (a*d-b*c)=(sq a+sq b)*(sq c+sq d) := by
    rw [plusSq,minus,same,shuffle,inverse,Int.add_zero,mulsq,mulsq,mulsq,mulsq,
        distributeLeft,distribute,distribute,
        shuffle (sq a*sq c),comm (sq b*sq d) (sq b*sq c)]
  rw [←eq]
  have g := orderJoin (refl (sq (a*c+b*d))) (nn (a*d-b*c))
  rw [Int.add_zero] at g
  exact g

-- Rational upper receipt, in one integer stock, for four copies of a chord.
def Cap (x y r : Int) := 0≤r ∧ 16*(sq x+sq y)≤sq r

theorem addCap (e : Cap a b u) (f : Cap c d v) : Cap (a+c) (b+d) (u+v) := by
  have q : 16*(a*c+b*d)≤u*v := by
    apply sq_le (nonneg e.1 f.1)
    rw [mulsq,mulsq]
    have z : 0≤sq c+sq d := by
      have t := orderJoin (nn c) (nn d)
      rw [Int.add_zero] at t
      exact t
    have h := scale0 (nonneg (weak (positive 15)) z) e.2
    rw [timesComm,timesComm _ (sq u)] at h
    have t := scale0 (nn u) f.2
    apply tri (scale (mulPos (positive 15) (positive 15)) (dot a b c d))
    apply tri _ t
    simp only [sq,slide,switch,timesComm] at h ⊢
    exact h
  have m := orderJoin e.1 f.1
  rw [Int.add_zero] at m
  refine ⟨m,?_⟩
  rw [plusSq,plusSq b d,shuffle (sq a+sq c),shuffle (sq a),distribute,distribute,shuffle (a*c),
    distribute 16 (a*c+b*d),plusSq]
  exact orderJoin (orderJoin e.2 f.2) (orderJoin q q)

theorem rescale (p : 0<d) : Cap (a*d) (b*d) (u*d) ↔ Cap a b u := by
  unfold Cap
  rw [mulsq,mulsq,mulsq,←distributeLeft,←slide,timesComm _ (sq d),
    timesComm (sq u) (sq d),timesComm u d]
  constructor
  · intro e
    exact ⟨unscale p (by rw [Int.mul_zero];exact e.1),unscale (mulPos p p) e.2⟩
  intro e
  exact ⟨nonneg (weak p) e.1,scale (mulPos p p) e.2⟩

structure Vertex where
  num : Int × Int
  den : Int
  pos : 0<den

def dx (f : Int × Int → Int) (A B : Vertex) :=
  f B.num*A.den - f A.num*B.den

def Top (A B : Vertex) (l : Value) :=
  Cap (dx Prod.fst A B*l.d) (dx Prod.snd A B*l.d) (l.v*(B.den*A.den))

def Bottom (A B : Vertex) (l : Value) := 0≤l.v ∧
  sq l.v*sq (B.den*A.den) ≤ 16*sqGap B.num A.num B.den A.den*sq l.d

variable {A B C : Vertex} {l h : Value}

theorem top_test : Top A B l ↔ 0≤l.v ∧
    16*sqGap B.num A.num B.den A.den*sq l.d ≤ sq l.v*sq (B.den*A.den) := by
  unfold Top Cap
  rw [mulsq,mulsq,mulsq,←distributeLeft,←slide 16,timesComm l.v]
  have p := mulPos B.pos A.pos
  exact ⟨fun e => ⟨unscale p (by rw [Int.mul_zero];exact e.1),e.2⟩,
    fun e => ⟨nonneg (weak p) e.1,e.2⟩⟩

theorem dominate (e : Bottom A B l) (g : Top A B h) : le l h := by
  have f := top_test.mp g
  apply sq_le (nonneg f.1 (weak l.pos))
  rw [mulsq,mulsq]
  have m := mulPos B.pos A.pos
  apply unscale (mulPos m m)
  have r := scale (mulPos h.pos h.pos) e.2
  have s := scale (mulPos l.pos l.pos) f.2
  simp only [sq,slide,switch,timesComm] at r s ⊢
  exact tri r s

theorem triangle (e : Top A B l) (f : Top B C h) : Top A C (add l h) := by
  have q := addCap ((rescale (mulPos C.pos h.pos)).mpr e)
      ((rescale (mulPos A.pos l.pos)).mpr f)
  have t (g : Int × Int → Int) :
      dx g A B*l.d*(C.den*h.d)+dx g B C*h.d*(A.den*l.d)=
      dx g A C*(add l h).d*B.den := by
    dsimp only [dx,add,AdjacentSplice.plus]
    simp only [subTimes,timesSub,slide,switch,timesComm]
    exact close _ _ _
  have r : l.v*(B.den*A.den)*(C.den*h.d)+h.v*(C.den*B.den)*(A.den*l.d)=
      (add l h).v*(C.den*A.den)*B.den := by
    dsimp only [add,AdjacentSplice.plus]
    apply anti <;> simp only [distribute,distributeLeft,slide,switch,timesComm] <;> exact refl _
  rw [t,t,r] at q
  exact (rescale B.pos).mp q

#print axioms dot
#print axioms addCap
#print axioms rescale
#print axioms top_test
#print axioms dominate
#print axioms triangle
end CircleChart
