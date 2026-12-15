import PairArithmetic
set_option autoImplicit false
namespace FreeProofAction.CertifiedCRT
open PairArithmetic (asc comm distribute distributeLeft inverse timesComm natTimes zeroTimes)

private theorem zeroAdd (a : Int) : 0+a=a := (comm _ _).trans (Int.add_zero _)

private theorem turn (a b c : Int) : a+b+c=a+c+b := by
  rw [asc,comm b c,←asc]

private theorem mulMinus (x y : Int) : x*(-y)= -(x*y) := by
  have h : x*y+x*(-y)=0 := (distribute x y (-y)).symm.trans
    ((congrArg (fun z=>x*z) (inverse y)).trans (Int.mul_zero _))
  calc
    x*(-y)=0+x*(-y) := (zeroAdd _).symm
    _=(-(x*y)+x*y)+x*(-y) := by rw [comm (-(x*y)),inverse]
    _= -(x*y) := by rw [asc,h,Int.add_zero]

private theorem minusMul (x y : Int) : (-x)*y= -(x*y) := by
  rw [timesComm (-x) y,mulMinus,timesComm y x]

private theorem mulAsc (x y z : Int) : x*y*z=x*(y*z) := by
  cases x with
  | ofNat k => exact (natTimes k y z).symm
  | negSucc k =>
    change (-(Int.ofNat (k+1)))*y*z=(-(Int.ofNat (k+1)))*(y*z)
    rw [minusMul _ y,minusMul _ z,minusMul _ (y*z),natTimes]


def Face (m x y : Int) : Prop := ∃ a : Int, x=y+m*a

structure JoinUnit (m n : Int) where
  u : Int
  v : Int
  balance : m*u+n*v=1

theorem face_delta {m x y : Int} : Face m x y ↔ ∃ a : Int, x-y=m*a := by
  constructor
  · intro ⟨a,h⟩
    refine ⟨a,?_⟩
    rw [h,Int.sub_eq_add_neg,turn,inverse,zeroAdd]
  · intro ⟨a,h⟩
    refine ⟨a,?_⟩
    have e := congrArg (fun k=>k+y) h
    change (x-y)+y=m*a+y at e
    rw [Int.sub_eq_add_neg,asc,comm (-y),inverse,Int.add_zero,comm (m*a) y] at e
    exact e

theorem product_faces {m n x y : Int} (c : JoinUnit m n) :
    Face (m*n) x y ↔ Face m x y ∧ Face n x y := by
  constructor
  · intro hh
    obtain ⟨q,h⟩ := hh
    constructor
    · exact ⟨n*q,h.trans (congrArg (fun z=>y+z) (mulAsc m n q))⟩
    · exact ⟨m*q,h.trans (congrArg (fun z=>y+z) ((congrArg (fun t=>t*q) (timesComm m n)).trans (mulAsc n m q)))⟩
  · intro hh
    obtain ⟨a,ha⟩ := face_delta.mp hh.1
    obtain ⟨b,hb⟩ := face_delta.mp hh.2
    apply face_delta.mpr
    refine ⟨c.u*b+c.v*a,?_⟩
    calc
      x-y=(m*c.u+n*c.v)*(x-y) := by rw [c.balance,Int.one_mul]
      _=(m*c.u)*(x-y)+(n*c.v)*(x-y) := distributeLeft _ _ _
      _=(m*c.u)*(n*b)+(n*c.v)*(m*a) :=
        (congrArg (fun z=>(m*c.u)*z+(n*c.v)*(x-y)) hb).trans
          (congrArg (fun z=>(m*c.u)*(n*b)+(n*c.v)*z) ha)
      _=(m*n)*(c.u*b)+(m*n)*(c.v*a) := by
        rw [mulAsc m c.u,mulAsc n c.v,←mulAsc c.u n,
          timesComm c.u n,mulAsc n c.u,←mulAsc c.v m,
          timesComm c.v m,mulAsc m c.v,←mulAsc m n,
          ←mulAsc n m,timesComm n m]
      _=(m*n)*(c.u*b+c.v*a) := (distribute _ _ _).symm

private theorem affine_mix (p q r s : Int) (h : p+q=1) :
    p*r+q*s=r+q*(s-r) := by
  have e : s=r+(s-r) := by
    rw [Int.sub_eq_add_neg,←asc,turn,inverse,zeroAdd]
  calc
    p*r+q*s=p*r+q*(r+(s-r)) := congrArg (fun z=>p*r+q*z) e
    _=(p*r+q*r)+q*(s-r) := by rw [distribute,←asc]
    _=r+q*(s-r) := by rw [←distributeLeft,h,Int.one_mul]

def glue {m n : Int} (c : JoinUnit m n) (r s : Int) : Int :=
  (n*c.v)*r+(m*c.u)*s

theorem glue_faces {m n : Int} (c : JoinUnit m n) (r s : Int) :
    Face m (glue c r s) r ∧ Face n (glue c r s) s := by
  have rev : n*c.v+m*c.u=1 := (comm _ _).trans c.balance
  constructor
  · refine ⟨c.u*(s-r),?_⟩
    unfold glue
    rw [affine_mix _ _ r s rev,mulAsc]
  · refine ⟨c.v*(r-s),?_⟩
    unfold glue
    rw [comm ((n*c.v)*r),affine_mix _ _ s r c.balance,mulAsc]

theorem face_trans {m x y z : Int} (a : Face m x y) (b : Face m y z) : Face m x z := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,g⟩ := b
  refine ⟨v+u,?_⟩
  rw [h,g,distribute,asc]

theorem face_symm {m x y : Int} (a : Face m x y) : Face m y x := by
  obtain ⟨u,h⟩ := a
  refine ⟨-u,?_⟩
  rw [h,mulMinus,asc,inverse,Int.add_zero]

theorem exact_glue {m n : Int} (c : JoinUnit m n) (r s x : Int) :
    (Face m x r ∧ Face n x s) ↔ Face (m*n) x (glue c r s) := by
  have h := glue_faces c r s
  constructor
  · intro z
    exact (product_faces c).mpr ⟨face_trans z.1 (face_symm h.1),face_trans z.2 (face_symm h.2)⟩
  · intro z
    have p := (product_faces c).mp z
    exact ⟨face_trans p.1 h.1,face_trans p.2 h.2⟩

#print axioms face_delta
#print axioms product_faces
#print axioms glue_faces
#print axioms exact_glue
end FreeProofAction.CertifiedCRT

