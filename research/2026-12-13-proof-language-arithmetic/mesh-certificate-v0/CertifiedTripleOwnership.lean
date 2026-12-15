import CertifiedCRTStack
set_option autoImplicit false
namespace FreeProofAction.CertifiedCRT.Triple

open PairArithmetic (asc comm distribute distributeLeft inverse timesComm natTimes)
private theorem zeroAdd (a : Int) : 0+a=a := (comm _ _).trans (Int.add_zero _)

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




structure MulWitness (p x : Int) where
  quotient : Int
  exact : x=p*quotient

def Own (p x : Int) : Prop := Nonempty (MulWitness p x)

theorem own_face (p x : Int) : Own p x ↔ Face p x 0 := by
  constructor
  · intro ⟨w⟩
    exact ⟨w.quotient,w.exact.trans (zeroAdd _).symm⟩
  · intro ⟨q,h⟩
    exact ⟨⟨q,h.trans (zeroAdd _)⟩⟩

def swapUnit {a b : Int} (e : JoinUnit a b) : JoinUnit b a :=
  ⟨e.v,e.u,(comm _ _).trans e.balance⟩

def multiplyRight {p x : Int} (w : MulWitness p x) (y : Int) : MulWitness p (x*y) :=
  ⟨w.quotient*y, (congrArg (fun z=>z*y) w.exact).trans (mulAsc _ _ _)⟩

def multiplyLeft {p x : Int} (w : MulWitness p x) (y : Int) : MulWitness p (y*x) :=
  ⟨w.quotient*y, (timesComm _ _).trans (multiplyRight w y).exact⟩

def cancelUnit {p x y : Int} (e : JoinUnit p x) (w : MulWitness p (x*y)) : MulWitness p y := by
  refine ⟨e.u*y+e.v*w.quotient,?_⟩
  calc
    y=(p*e.u+x*e.v)*y := by rw [e.balance,Int.one_mul]
    _=p*(e.u*y)+e.v*(x*y) := by rw [distributeLeft,mulAsc p, timesComm x e.v,mulAsc e.v]
    _=p*(e.u*y)+e.v*(p*w.quotient) := congrArg (fun z=>p*(e.u*y)+e.v*z) w.exact
    _=p*(e.u*y)+p*(e.v*w.quotient) := by rw [←mulAsc e.v,timesComm e.v p,mulAsc p]
    _=p*(e.u*y+e.v*w.quotient) := (distribute _ _ _).symm

theorem disjoint_pair {p a b : Int} (noUnit : ¬Own p 1) (c : JoinUnit a b)
    (ha : Own p a) (hb : Own p b) : False := by
  obtain ⟨ua⟩ := ha
  obtain ⟨ub⟩ := hb
  apply noUnit
  refine ⟨⟨ua.quotient*c.u+ub.quotient*c.v,?_⟩⟩
  calc
    1=a*c.u+b*c.v := c.balance.symm
    _=(p*ua.quotient)*c.u+b*c.v := congrArg (fun z=>z*c.u+b*c.v) ua.exact
    _=(p*ua.quotient)*c.u+(p*ub.quotient)*c.v :=
      congrArg (fun z=>(p*ua.quotient)*c.u+z*c.v) ub.exact
    _=p*(ua.quotient*c.u+ub.quotient*c.v) := by rw [mulAsc p,mulAsc p,←distribute]

def subtractOwner {p a b c : Int} (eq : c=a+b)
    (ha : MulWitness p a) (hc : MulWitness p c) : MulWitness p b := by
  refine ⟨hc.quotient-ha.quotient,?_⟩
  calc
    b=(a+b)-a := by
      rw [Int.sub_eq_add_neg,asc,comm b (-a),←asc,inverse,zeroAdd]
    _=c-a := congrArg (fun z=>z-a) eq.symm
    _=p*hc.quotient-a := congrArg (fun z=>z-a) hc.exact
    _=p*hc.quotient-p*ha.quotient := congrArg (fun z=>p*hc.quotient-z) ha.exact
    _=p*(hc.quotient-ha.quotient) := by
      rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,distribute,mulMinus]

theorem disjoint_three {p a b c : Int} (noUnit : ¬Own p 1) (e : JoinUnit a b) (eq : c=a+b) :
    (Own p a→Own p b→False) ∧ (Own p a→Own p c→False) ∧ (Own p b→Own p c→False) := by
  refine ⟨disjoint_pair noUnit e,?_,?_⟩
  · intro ⟨wa⟩ ⟨wc⟩
    exact disjoint_pair noUnit e ⟨wa⟩ ⟨subtractOwner eq wa wc⟩
  · intro ⟨wb⟩ ⟨wc⟩
    exact disjoint_pair noUnit e ⟨subtractOwner (eq.trans (comm _ _)) wb wc⟩ ⟨wb⟩

inductive Read (p x : Int) : Type where
  | hit : MulWitness p x→Read p x
  | invert : JoinUnit p x→Read p x

inductive Owner (p a b c : Int) : Type where
  | first : MulWitness p a→(¬Own p b)→(¬Own p c)→Owner p a b c
  | second : MulWitness p b→(¬Own p a)→(¬Own p c)→Owner p a b c
  | third : MulWitness p c→(¬Own p a)→(¬Own p b)→Owner p a b c

def recoverOwner {p a b c : Int} (noUnit : ¬Own p 1) (e : JoinUnit a b) (eq : c=a+b)
    (prod : MulWitness p (a*b*c)) (ra : Read p a) (rb : Read p b) : Owner p a b c := by
  have no := disjoint_three noUnit e eq
  cases ra with
  | hit wa => exact .first wa (no.1 ⟨wa⟩) (no.2.1 ⟨wa⟩)
  | invert ja =>
    cases rb with
    | hit wb => exact .second wb (fun h=>no.1 h ⟨wb⟩) (no.2.2 ⟨wb⟩)
    | invert jb =>
      let wc := cancelUnit (swapUnit (joinProduct (swapUnit ja) (swapUnit jb))) prod
      exact .third wc (fun h=>no.2.1 h ⟨wc⟩) (fun h=>no.2.2 h ⟨wc⟩)

theorem exact_support {p a b c : Int} (noUnit : ¬Own p 1) (e : JoinUnit a b) (eq : c=a+b)
    (ra : Read p a) (rb : Read p b) :
    Own p (a*b*c) ↔ Own p a ∨ Own p b ∨ Own p c := by
  constructor
  · intro ⟨w⟩
    cases recoverOwner noUnit e eq w ra rb with
    | first h _ _ => exact Or.inl ⟨h⟩
    | second h _ _ => exact Or.inr (Or.inl ⟨h⟩)
    | third h _ _ => exact Or.inr (Or.inr ⟨h⟩)
  · intro h
    cases h with
    | inl u =>
      obtain ⟨w⟩ := u
      exact ⟨multiplyRight (multiplyRight w b) c⟩
    | inr u =>
      cases u with
      | inl z =>
        obtain ⟨w⟩ := z
        exact ⟨multiplyRight (multiplyLeft w a) c⟩
      | inr z =>
        obtain ⟨w⟩ := z
        exact ⟨multiplyLeft w (a*b)⟩

#print axioms own_face
#print axioms cancelUnit
#print axioms disjoint_three
#print axioms recoverOwner
#print axioms exact_support
end FreeProofAction.CertifiedCRT.Triple

