import PlanarFTC
set_option autoImplicit false
namespace PlanarAlgebra
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector turn)
open AdjacentSplice (Same)
open OrientedCut (neg)
open MovingWindow (atom)
variable {z w v : Vector} {s a b c d e f t : Int}

def EqV (z w : Vector) := Same z.1 w.1 ∧ Same z.2 w.2
def A (z : Vector) := z.1.v*z.2.d
def B (z : Vector) := z.2.v*z.1.d
def D (z : Vector) := z.1.d*z.2.d
theorem stock (z : Vector) : 0<D z := mulPos z.1.pos z.2.pos
def pack (a b d : Int) (hd : 0<d) : Vector := (⟨a,d,hd⟩,⟨b,d,hd⟩)
def one : Vector := pack 1 0 1 (positive 0)
def zero : Vector := pack 0 0 1 (positive 0)
def basis : Vector := pack 0 1 1 (positive 0)

-- Algebra with basis square s. No common stock for either input required.
def R (s a b c e : Int) := a*c+(s*b)*e
def I (a b c e : Int) := b*c+a*e
def det (s a b : Int) := a*a-(s*b)*b
def norm (s : Int) (z : Vector) := det s (A z) (B z)
def mul (s : Int) (z w : Vector) : Vector :=
  pack (R s (A z) (B z) (A w) (B w)) (I (A z) (B z) (A w) (B w))
    (D z*D w) (mulPos (stock z) (stock w))

private theorem nt (a b : Int) : (-a)*b= -(a*b) := by
  rw [timesComm,timesNeg,timesComm]
private theorem right (a : Int) : a*1=a := (timesComm _ _).trans (Int.one_mul _)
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

theorem decode (p : 0<d) (q : 0<f) :
    EqV (pack a b d p) (pack c e f q) ↔ a*f=c*d ∧ b*f=e*d := Iff.rfl

theorem unit_iff : EqV (mul s z w) one ↔
    R s (A z) (B z) (A w) (B w)=D z*D w ∧ I (A z) (B z) (A w) (B w)=0 := by
  unfold mul one
  apply decode _ _ |>.trans
  rw [right,right,Int.one_mul,zeroTimes]

theorem left_elim (s a b c e : Int) : det s a b*c =
    a*R s a b c e - (s*b)*I a b c e := by
  unfold det R I
  rw [subTimes,distribute,distribute,slide a a,slide (s*b) b,switch a (s*b),
    Int.sub_eq_add_neg (a:=_+_),flipSum,shuffle,inverse,Int.add_zero]
  rfl

theorem right_elim (s a b c e : Int) : det s a b*e =
    a*I a b c e - b*R s a b c e := by
  unfold det R I
  rw [subTimes,distribute,distribute,slide a a,slide (s*b) b,switch a b,
    switch b (s*b),comm (b*(a*c)),comm (b*(a*c)),Int.sub_eq_add_neg (a:=_+_),
    flipSum,shuffle,inverse,Int.add_zero]
  rfl

theorem necessary (h : EqV (mul s z w) one) : norm s z ≠ 0 := by
  intro bad
  obtain ⟨r,i⟩ := unit_iff.mp h
  have u := left_elim s (A z) (B z) (A w) (B w)
  have v := right_elim s (A z) (B z) (A w) (B w)
  unfold norm at bad
  rw [bad,zeroTimes,r,i,Int.mul_zero,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero] at u
  rw [bad,zeroTimes,r,i,Int.mul_zero,Int.sub_eq_add_neg,comm,Int.add_zero] at v
  have p := mulPos (stock z) (stock w)
  have az := cancel p (u.symm.trans (zeroTimes _).symm)
  have bz := congrArg Neg.neg v
  rw [Int.neg_zero,Int.neg_neg] at bz
  have bz' := cancel p (bz.symm.trans (zeroTimes _).symm)
  unfold R at r
  rw [az,bz',zeroTimes,Int.mul_zero,zeroTimes,Int.add_zero] at r
  exact ne p r.symm

theorem conjugate (s a b t : Int) :
    R s a b (a*t) (-(b*t))=det s a b*t ∧ I a b (a*t) (-(b*t))=0 := by
  unfold R det I
  rw [timesNeg,timesNeg,subTimes,slide a a,slide (s*b) b,switch b a,inverse]
  exact ⟨rfl,rfl⟩

def inv (s : Int) (z : Vector) (p : norm s z ≠ 0) : Vector :=
  pack (A z*(D z*norm s z)) (-(B z*(D z*norm s z))) _ (square p)

theorem reciprocal (p : norm s z ≠ 0) : EqV (mul s z (inv s z p)) one := by
  apply unit_iff.mpr
  let t := D z*norm s z
  let f := norm s z*norm s z
  have r := conjugate s (A z) (B z) (t*f)
  change R s (A z) (B z) ((A z*t)*f) ((-(B z*t))*f)=D z*(f*f) ∧
    I (A z) (B z) ((A z*t)*f) ((-(B z*t))*f)=0
  rw [nt,slide (A z),slide (B z),r.1,r.2]
  refine ⟨?_,rfl⟩
  change norm s z*((D z*norm s z)*f)=D z*(f*f)
  rw [slide,switch (norm s z) (D z),←slide (norm s z)]

theorem criterion : (∃ w, EqV (mul s z w) one) ↔ norm s z ≠ 0 :=
  ⟨fun ⟨_,h⟩ => necessary h,fun p => ⟨_,reciprocal p⟩⟩
#print axioms left_elim
#print axioms right_elim
#print axioms necessary
#print axioms reciprocal
#print axioms criterion

private theorem nn (a : Int) : 0≤a*a := by
  by_cases e : a=0
  · rw [e,zeroTimes];exact refl _
  exact weak (square e)

private theorem prod_zero : a*b=0 ↔ a=0 ∨ b=0 := by
  constructor
  · intro h
    by_cases e : b=0
    · exact .inr e
    have w := congrArg (fun r => r*b) h
    dsimp only at w
    rw [slide,zeroTimes] at w
    exact .inl (cancel (square e) (w.trans (zeroTimes _).symm))
  rintro (rfl|rfl)
  · exact zeroTimes _
  exact Int.mul_zero _

private theorem difference : a-b=0 ↔ a=b := by
  constructor
  · intro h
    have w := congrArg (fun r => r+b) h
    dsimp only at w
    rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm 0,Int.add_zero] at w
    exact w
  rintro rfl
  exact diag _

theorem zero_iff : EqV z zero ↔ A z=0 ∧ B z=0 := by
  dsimp only [EqV,Same,zero,pack]
  rw [right,right,zeroTimes,zeroTimes]
  exact ⟨fun h => ⟨prod_zero.mpr (.inl h.1),prod_zero.mpr (.inl h.2)⟩,
    fun h => ⟨(prod_zero.mp h.1).resolve_right (ne z.2.pos),
      (prod_zero.mp h.2).resolve_right (ne z.1.pos)⟩⟩

theorem complex_zero : norm (-1) z=0 ↔ EqV z zero := by
  unfold norm det
  rw [nt 1,Int.one_mul,nt,Int.sub_eq_add_neg,Int.neg_neg]
  apply Iff.trans _ zero_iff.symm
  constructor
  · intro h
    have l : A z*A z≤0 := by
      have q := orderJoin (refl (A z*A z)) (nn (B z))
      rw [Int.add_zero,h] at q
      exact q
    have r : B z*B z≤0 := by
      have q := orderJoin (nn (A z)) (refl (B z*B z))
      rw [comm 0,Int.add_zero,h] at q
      exact q
    exact ⟨(prod_zero.mp (anti l (nn _))).elim id id,(prod_zero.mp (anti r (nn _))).elim id id⟩
  rintro ⟨u,v⟩
  rw [u,v,zeroTimes,Int.add_zero]

theorem split_zero : norm 1 z=0 ↔ Same z.1 z.2 ∨ Same z.1 (neg z.2) := by
  have factor (x y : Int) : (x-y)*(x- -y)=x*x-y*y := by
    rw [Int.sub_eq_add_neg (a:=x) (b:=-y),Int.neg_neg,subTimes,distribute,distribute,
      timesComm y x,Int.sub_eq_add_neg (a:=_+_),flipSum,comm (-(x*y)),shuffle,inverse,Int.add_zero]
    rfl
  unfold norm det
  rw [Int.one_mul,←factor]
  apply prod_zero.trans
  dsimp only [Same,OrientedCut.neg]
  rw [nt]
  exact ⟨fun h => h.imp difference.mp difference.mp,fun h => h.imp difference.mpr difference.mpr⟩

theorem complex : (∃ w, EqV (mul (-1) z w) one) ↔ ¬EqV z zero :=
  criterion.trans (not_congr complex_zero)

theorem split : (∃ w, EqV (mul 1 z w) one) ↔ ¬Same z.1 z.2 ∧ ¬Same z.1 (neg z.2) :=
  criterion.trans ⟨fun h => ⟨fun e => h (split_zero.mpr (.inl e)),
     fun e => h (split_zero.mpr (.inr e))⟩,
    fun h e => (split_zero.mp e).elim h.1 h.2⟩

theorem actions (z : Vector) :
    EqV (mul (-1) basis z) (turn .i z) ∧ EqV (mul 1 basis z) (turn .j z) := by
  dsimp only [EqV,Same,mul,pack,basis,A,B,D,R,I,turn,OrientedCut.neg]
  simp only [zeroTimes,Int.one_mul,nt,comm 0,Int.add_zero]
  constructor <;> constructor <;> apply anti <;>
    simp only [slide,switch,timesComm] <;> exact refl _

#print axioms complex_zero
#print axioms split_zero
#print axioms complex
#print axioms split
#print axioms actions
end PlanarAlgebra
