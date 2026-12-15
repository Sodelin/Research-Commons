import CertifiedCRTWitness
set_option autoImplicit false
namespace FreeProofAction.CertifiedCRT

open PairArithmetic (asc comm distribute inverse timesComm natTimes)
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



private theorem mulPair (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [←mulAsc (a*b) c d,mulAsc a b c,timesComm b c,←mulAsc a c b,mulAsc (a*c) b d]

def joinProduct {a b n : Int} (A : JoinUnit a n) (B : JoinUnit b n) : JoinUnit (a*b) n := by
  refine ⟨A.u*B.u,(a*A.u)*B.v+A.v,?_⟩
  calc
    (a*b)*(A.u*B.u)+n*((a*A.u)*B.v+A.v)=
      (a*A.u)*(b*B.u)+((a*A.u)*(n*B.v)+n*A.v) := by
        rw [mulPair a b A.u B.u,distribute,←mulAsc n, timesComm n (a*A.u),mulAsc (a*A.u) n B.v]
    _=(a*A.u)*(b*B.u+n*B.v)+n*A.v := by rw [distribute,asc]
    _=1 := by rw [B.balance,timesComm (a*A.u) 1,Int.one_mul,A.balance]

inductive Inventory : Int→Type where
  | empty : Inventory 1
  | extend {p m : Int} : Inventory p→Int→JoinUnit p m→Inventory (p*m)

def Fits {m : Int} (s : Inventory m) (x : Int) : Prop :=
  match s with
  | .empty => True
  | @Inventory.extend p m old target _ => Fits old x ∧ Face m x target

def realize {m : Int} (s : Inventory m) : Int :=
  match s with
  | .empty => 0
  | .extend old target u => glue u (realize old) target

theorem fit_fibre {m : Int} (s : Inventory m) (x : Int) :
    Fits s x ↔ Face m x (realize s) := by
  induction s with
  | empty =>
    constructor
    · intro _
      exact ⟨x,(Int.add_zero x).symm.trans ((comm x 0).trans (congrArg (fun z=>0+z) (Int.one_mul x).symm))⟩
    · intro _
      exact True.intro
  | @extend p m old target j ih =>
    constructor
    · intro q
      exact (exact_glue j _ _ _).mp ⟨ih.mp q.1,q.2⟩
    · intro q
      have w := (exact_glue j _ _ _).mpr q
      exact ⟨ih.mpr w.1,w.2⟩

private theorem reflexive (m x : Int) : Face m x x :=
  ⟨0, ((congrArg (fun z=>x+z) (Int.mul_zero m)).trans (Int.add_zero x)).symm⟩

theorem realize_fits {m : Int} (s : Inventory m) : Fits s (realize s) :=
  (fit_fibre s (realize s)).mpr (reflexive _ _)

theorem at_any_fit {m : Int} (s : Inventory m) {x y : Int} (given : Fits s y) :
    Fits s x ↔ Face m x y := by
  have f := (fit_fibre s y).mp given
  constructor
  · intro h
    exact face_trans ((fit_fibre s x).mp h) (face_symm f)
  · intro h
    exact (fit_fibre s x).mpr (face_trans h f)

def AllJoin {p : Int} (s : Inventory p) (n : Int) : Type :=
  match s with
  | .empty => PUnit
  | @Inventory.extend a b old _ _ => AllJoin old n × JoinUnit b n

def prefixJoin {p : Int} (s : Inventory p) (n : Int) (c : AllJoin s n) : JoinUnit p n :=
  match s with
  | .empty => ⟨1,0,((congrArg (fun z=>1+z) (Int.mul_zero n)).trans (Int.add_zero 1))⟩
  | .extend old _ _ => joinProduct (prefixJoin old n c.1) c.2

def addPairwise {p : Int} (s : Inventory p) (n target : Int) (c : AllJoin s n) : Inventory (p*n) :=
  .extend s target (prefixJoin s n c)

theorem pairwise_extend {p : Int} (s : Inventory p) (n target : Int) (c : AllJoin s n) :
    Fits (addPairwise s n target c) (realize (addPairwise s n target c)) ∧
    (∀ x, (Fits s x ∧ Face n x target) ↔
      Face (p*n) x (realize (addPairwise s n target c))) :=
  ⟨realize_fits _,fun x=>fit_fibre (addPairwise s n target c) x⟩

theorem same_conditions {a b : Int} (s : Inventory a) (t : Inventory b)
    (same : ∀ x, Fits s x ↔ Fits t x) :
    (∀ x, Face a x (realize s) ↔ Face b x (realize t)) ∧
      Face a (realize t) (realize s) ∧ Face b (realize s) (realize t) := by
  exact ⟨fun x=> (fit_fibre s x).symm.trans ((same x).trans (fit_fibre t x)),
    (fit_fibre s _).mp ((same _).mpr (realize_fits t)),
    (fit_fibre t _).mp ((same _).mp (realize_fits s))⟩

#print axioms joinProduct
#print axioms fit_fibre
#print axioms realize_fits
#print axioms at_any_fit
#print axioms pairwise_extend
#print axioms same_conditions
end FreeProofAction.CertifiedCRT

