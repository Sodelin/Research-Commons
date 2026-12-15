import CertifiedFiniteOwnership
set_option autoImplicit false
namespace FreeProofAction.CertifiedCRT.CoOwner

open PairArithmetic (asc comm distribute distributeLeft inverse timesComm natTimes)

open Triple (MulWitness Own swapUnit multiplyRight cancelUnit)
open FiniteOwner (Located WitnessReads address same_address liftOwner full_coverage)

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





def splitFirst {d e x : Int} (hit : MulWitness (d*e) x) : MulWitness d x :=
  ⟨e*hit.quotient,hit.exact.trans (mulAsc _ _ _)⟩

def splitSecond {d e x : Int} (hit : MulWitness (d*e) x) : MulWitness e x :=
  ⟨d*hit.quotient, hit.exact.trans
    ((congrArg (fun z=>z*hit.quotient) (timesComm d e)).trans (mulAsc _ _ _))⟩

def composeDivisors {d e x : Int} (unit : JoinUnit d e)
    (left : MulWitness d x) (right : MulWitness e x) : MulWitness (d*e) x :=
  let help : MulWitness e (d*left.quotient) := ⟨right.quotient,left.exact.symm.trans right.exact⟩
  let k := cancelUnit (swapUnit unit) help
  ⟨k.quotient,left.exact.trans ((congrArg (fun z=>d*z) k.exact).trans (mulAsc _ _ _).symm)⟩

def leftLocation (d e : Int) {m : Int} (s : Inventory m)
    (q : Located (d*e) s) : Located d s :=
  match s with
  | .empty => Empty.elim q
  | .extend old _ _ =>
    match q with
    | .inl p => .inl (leftLocation d e old p)
    | .inr w => .inr (splitFirst w)

def rightLocation (d e : Int) {m : Int} (s : Inventory m)
    (q : Located (d*e) s) : Located e s :=
  match s with
  | .empty => Empty.elim q
  | .extend old _ _ =>
    match q with
    | .inl p => .inl (rightLocation d e old p)
    | .inr w => .inr (splitSecond w)

theorem projected_addresses (d e : Int) {m : Int} (s : Inventory m)
    (q : Located (d*e) s) :
    address d s (leftLocation d e s q)=address (d*e) s q ∧
    address e s (rightLocation d e s q)=address (d*e) s q := by
  induction s with
  | empty => exact Empty.elim q
  | @extend a b old target u ih =>
    change Located (d*e) old ⊕ MulWitness (d*e) b at q
    cases q with
    | inl p =>
      exact ⟨congrArg (fun j=>j+1) (ih p).1,congrArg (fun j=>j+1) (ih p).2⟩
    | inr p => exact ⟨rfl,rfl⟩

private theorem notZero (n : Nat) : n+1≠0 := fun h=>Nat.not_succ_le_zero n (Nat.le_of_eq h)

def mergeLocation {d e : Int} (unit : JoinUnit d e) :
    {m : Int} → (s : Inventory m) → (a : Located d s) → (b : Located e s) →
      address d s a=address e s b → Located (d*e) s
  | _, .empty, a, _, _ => Empty.elim a
  | _, .extend old _ _, a, b, same =>
    match a, b with
    | Sum.inl x, Sum.inl y =>
      Sum.inl (mergeLocation unit old x y (Nat.succ.inj same))
    | Sum.inl x, Sum.inr y =>
      False.elim (notZero _ same)
    | Sum.inr x, Sum.inl y =>
      False.elim (notZero _ same.symm)
    | Sum.inr x, Sum.inr y => Sum.inr (composeDivisors unit x y)

theorem shared_location {d e : Int} (unit : JoinUnit d e) {m : Int} (s : Inventory m) :
    Nonempty (Located (d*e) s) ↔
      ∃ (a : Located d s) (b : Located e s), address d s a=address e s b := by
  constructor
  · intro ⟨p⟩
    have h := projected_addresses d e s p
    exact ⟨leftLocation d e s p,rightLocation d e s p,h.1.trans h.2.symm⟩
  · intro ⟨a,b,h⟩
    exact ⟨mergeLocation unit s a b h⟩

theorem coowner_exact {d e : Int} (unit : JoinUnit d e) {m : Int} (s : Inventory m)
    (nd : ¬Own d 1) (ne : ¬Own e 1) (a : Located d s) (b : Located e s) :
    Own (d*e) m ∧
      (Nonempty (Located (d*e) s) ↔ address d s a=address e s b) := by
  refine ⟨⟨composeDivisors unit (liftOwner d s a) (liftOwner e s b)⟩,?_⟩
  constructor
  · intro ⟨p⟩
    have q := projected_addresses d e s p
    exact (same_address d s nd a (leftLocation d e s p)).trans
      (q.1.trans (q.2.symm.trans (same_address e s ne (rightLocation d e s p) b)))
  · intro equal
    exact ⟨mergeLocation unit s a b equal⟩

theorem distinct_composite_incomplete {d e : Int} (unit : JoinUnit d e) {m : Int} (s : Inventory m)
    (nd : ¬Own d 1) (ne : ¬Own e 1) (a : Located d s) (b : Located e s)
    (apart : address d s a≠address e s b) :
    Own (d*e) m ∧ ¬Nonempty (Located (d*e) s) ∧ ¬Nonempty (WitnessReads (d*e) s) := by
  have both := coowner_exact unit s nd ne a b
  have absent : ¬Nonempty (Located (d*e) s) := fun h=>apart (both.2.mp h)
  have nonUnit : ¬Own (d*e) 1 := fun ⟨h⟩=>nd ⟨splitFirst h⟩
  exact ⟨both.1,absent,fun ⟨reads⟩=>absent ((full_coverage (d*e) s nonUnit reads).mp both.1)⟩

#print axioms composeDivisors
#print axioms projected_addresses
#print axioms mergeLocation
#print axioms shared_location
#print axioms coowner_exact
#print axioms distinct_composite_incomplete
end FreeProofAction.CertifiedCRT.CoOwner

