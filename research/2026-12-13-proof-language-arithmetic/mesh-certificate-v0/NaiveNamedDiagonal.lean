import NamedCompletedSeams
import ZeroGraphExact0915
set_option autoImplicit false
namespace NaiveNamedDiagonal
open ModulusZone (Value)
open MovingWindow (atom)
open RelationalTail (Family Late Supply Cauchy Sep)
open SignedOrderCore PairArithmetic
open MixedMesh (stage)
open CutAudit (lt)
open WindowSlope (le)
open CutHost (rat)
open NamedWindowTransfer (restrict)
open NamedGraph (Agree constant)

def pulse (x : Value) (n : Nat) : Value :=
  if 0<x.v then if x.v*stage n<x.d then atom 1 else atom 0 else atom 0

def localName (x _ : Value) : Family := fun n v=>v=pulse x n

def naive : Family := fun n v=>∃ x y,
  Late (restrict (atom 0) (atom 1) (rat (atom 0))) n x ∧
  Late (restrict (atom 0) (atom 1) (rat (atom 1))) n y ∧
  lt x y ∧ localName x y n v

private theorem stageLe {i r : Nat} (h : i≤r) : stage i≤stage r := by
  have q : Int.ofNat i ≤ Int.ofNat r := by
    induction h with
    | refl => exact refl _
    | @step j _ ih =>
      exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin q (refl _)

theorem eventual (x : Value) : ∃ m : Nat, ∀ n, m≤n → pulse x n=atom 0 := by
  obtain ⟨m,e⟩ := oneRep x.pos
  refine ⟨m,?_⟩
  intro n mn
  unfold pulse
  by_cases p : 0<x.v
  · rw [if_pos p]
    have q := rightScale (positive n) (show 1≤x.v from p)
    rw [Int.one_mul] at q
    exact if_neg (fun t=>noLt (tri (e ▸ stageLe mn) q) t)
  exact if_neg p

theorem local_zero (x y : Value) : Agree (localName x y) (constant (atom 0)) := by
  obtain ⟨m,e⟩ := eventual x
  constructor
  · intro j hj
    refine ⟨m,?_⟩
    rintro _ _ ⟨n,mn,rfl⟩ ⟨_,_,rfl⟩ h
    rw [e n mn] at h
    exact noLt (refl _) (RelationalTail.pos hj h)
  · intro j hj
    refine ⟨m,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨n,mn,rfl⟩ h
    rw [e n mn] at h
    exact noLt (refl _) (RelationalTail.pos hj h)

private theorem right_end (n : Nat) :
    Late (restrict (atom 0) (atom 1) (rat (atom 1))) n (atom 1) :=
  NamedWindowTransfer.from_late (RealGrid.fixed _ n)
    ⟨show (0:Int)≤1 from weak (positive 0),refl _⟩

private theorem unit_lt (D : Int) (hD : 1<D) :
    lt (GaugeLedger.unit (tri (positive 0) (weak hD))) (atom 1) := by
  change 1*1<1*D
  rw [Int.one_mul,Int.one_mul]
  exact hD

theorem genuine_probe (n : Nat) :
    ∃ x, Late (restrict (atom 0) (atom 1) (rat (atom 0))) n x ∧
      lt (atom 0) x ∧ lt x (atom 1) ∧ pulse x n=atom 1 := by
  obtain ⟨l,u,lz,zu,fine,_,_⟩ := ClosureTag.estimate_rat (atom 0) (positive n)
  have up : 0<u.v := by
    change 0*u.d<u.v*1 at zu
    rw [zeroTimes,timesComm _ 1,Int.one_mul] at zu
    exact zu
  let D := stage n+u.d+1
  have nd : stage n<D := by
    have q : stage n≤stage n+u.d := by
      have e := orderJoin (refl (stage n)) (weak u.pos)
      rw [Int.add_zero] at e
      exact e
    exact weakStrict q (show stage n+u.d<D from refl _)
  have dp := tri (positive n) (weak nd)
  let x := GaugeLedger.unit dp
  have nz : lt (atom 0) x := by
    change 0*D<1*1
    rw [zeroTimes,Int.one_mul]
    exact positive 0
  have hD : 1<D := by
    apply weakStrict _ nd
    change (1:Int)≤Int.ofNat n+1
    rw [comm]
    exact (by
      have p := orderJoin (refl (1:Int)) (show 0≤Int.ofNat n from Int.NonNeg.mk _)
      rw [Int.add_zero] at p
      exact p)
  have xt : lt x (atom 1) := by
    change 1*1<1*D
    rw [Int.one_mul,Int.one_mul]
    exact hD
  have du : u.d≤D := by
    have p := orderJoin (weak (positive n)) (refl u.d)
    rw [comm 0,Int.add_zero] at p
    exact tri p (weak (show stage n+u.d<D from refl _))
  have xu : le x u := by
    change 1*u.d≤u.v*D
    have q := rightScale dp (show 1≤u.v from up)
    rw [Int.one_mul] at q ⊢
    exact tri du q
  have late : Late (RealGrid.guess (rat (atom 0))) n x :=
    ⟨n,Nat.le_refl _,l,u,lz,zu,fine,Spike.Stack.transV (weak lz) (weak nz),xu⟩
  refine ⟨x,NamedWindowTransfer.from_late late ⟨weak nz,weak xt⟩,nz,xt,?_⟩
  unfold pulse
  change (if (0:Int)<1 then if 1*stage n<D then _ else _ else _)=_
  rw [if_pos (show (0:Int)<1 from positive 0), Int.one_mul,if_pos nd]

theorem one_everywhere (n : Nat) : naive n (atom 1) := by
  obtain ⟨x,l,_,xy,p⟩ := genuine_probe n
  exact ⟨x,atom 1,l,right_end n,xy,p.symm⟩

theorem zero_everywhere (n : Nat) : naive n (atom 0) :=
  ⟨atom 0,atom 1,NamedWindowTransfer.from_late (RealGrid.fixed _ n)
    ⟨refl _,show (0:Int)≤1 from weak (positive 0)⟩,right_end n,positive 0,rfl⟩

theorem not_cauchy : ¬Cauchy naive := by
  intro c
  obtain ⟨n,q⟩ := c 1 (positive 0)
  have p : Sep 1 (atom 0) (atom 1) := by change (1:Int)≤1;exact refl _
  exact q (atom 1) (atom 0) ⟨n,Nat.le_refl _,one_everywhere n⟩
    ⟨n,Nat.le_refl _,zero_everywhere n⟩ p

theorem rescaled {x y : Value} (h : AdjacentSplice.Same x y) (n : Nat) :
    pulse x n=pulse y n := by
  have p : (0<x.v) ↔ (0<y.v) := by
    have pos (z : Value) : (0<z.v) ↔ lt (atom 0) z := by
      change (0<z.v) ↔ (0*z.d<z.v*1)
      rw [zeroTimes,timesComm z.v 1,Int.one_mul]
    exact (pos x).trans ((show lt (atom 0) x ↔ lt (atom 0) y from ⟨GaugeReplay.carryLt rfl h,GaugeReplay.carryLt rfl h.symm⟩).trans (pos y).symm)
  have q : (x.v*stage n<x.d) ↔ (y.v*stage n<y.d) := by
    have unit (z : Value) : (z.v*stage n<z.d) ↔ lt z (GaugeLedger.unit (positive n)) := by
      change (z.v*stage n<z.d) ↔ (z.v*stage n<1*z.d)
      rw [Int.one_mul]
    exact (unit x).trans ((show lt x (GaugeLedger.unit (positive n)) ↔ lt y (GaugeLedger.unit (positive n)) from ⟨GaugeReplay.carryLt h rfl,GaugeReplay.carryLt h.symm rfl⟩).trans (unit y).symm)
  unfold pulse
  by_cases z : 0<x.v
  · rw [if_pos z,if_pos (p.mp z)]
    by_cases b : x.v*stage n<x.d
    · rw [if_pos b,if_pos (q.mp b)]
    · rw [if_neg b,if_neg (fun c=>b (q.mpr c))]
  · rw [if_neg z,if_neg (fun t=>z (p.mpr t))]

private theorem zero_read {x y z : Value} {k : Int}
    (h : OrdinaryTag.Sum PointwiseReverseObstruction0910.Zero k x y z) : z.v=0 := by
  induction h with
  | leaf _ _ _ _ tag =>
    unfold PointwiseReverseObstruction0910.Zero at tag
    rw [tag]
    exact Int.mul_zero _
  | join _ _ ih jh =>
    change _ * _ + _ * _ = 0
    rw [ih,jh,zeroTimes,zeroTimes,Int.add_zero]

theorem exact_all :
    NamedCompletedSeams.Exact PointwiseReverseObstruction0910.Zero (atom 0) (atom 1) localName := by
  intro x y _ _ _
  obtain ⟨m,e⟩ := eventual x
  constructor
  · intro j hj
    refine ⟨m,?_⟩
    rintro u _ ⟨_,_,r⟩ ⟨n,mn,rfl⟩ p
    rw [e n mn] at p
    have z := zero_read r
    have same : AdjacentSplice.Same u (atom 0) := by
      change u.v*1=0*u.d
      rw [z,zeroTimes,zeroTimes]
    exact noLt (refl _) (RelationalTail.pos hj (GaugeReplay.carrySep rfl same p))
  · intro j hj
    refine ⟨m,?_⟩
    rintro _ u ⟨n,mn,rfl⟩ ⟨_,_,r⟩ p
    rw [e n mn] at p
    have z := zero_read r
    have same : AdjacentSplice.Same u (atom 0) := by
      change u.v*1=0*u.d
      rw [z,zeroTimes,zeroTimes]
    exact noLt (refl _) (RelationalTail.pos hj (GaugeReplay.carrySep same rfl p))

#print axioms rescaled
#print axioms exact_all
#print axioms eventual
#print axioms local_zero
#print axioms genuine_probe
#print axioms one_everywhere
#print axioms zero_everywhere
#print axioms not_cauchy
end NaiveNamedDiagonal
