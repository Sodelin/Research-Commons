import RationalGaugeLedger
set_option autoImplicit false
namespace LedgerGaugeRigidity
open ModulusZone (Value)
open AdjacentSplice (Same Sat same_trans)
open EndpointMotion (add)
open CoordinateStocks (Native)
open ArbitraryTag (Table)
open ReverseWindow (Ledger Cell)
open SignedOrderCore PairArithmetic

private theorem minus_eq (a b c : Int) : a-b=c ↔ a=c+b := by
  constructor
  · intro h
    have e := congrArg (fun x : Int=>x+b) h
    dsimp only at e
    rw [Int.sub_eq_add_neg,asc,comm (-b),PairArithmetic.inverse,Int.add_zero] at e
    exact e
  intro h
  rw [h,Int.sub_eq_add_neg,asc,PairArithmetic.inverse,Int.add_zero]

private theorem swap_sub (a b c d : Int) :
    (a-b)-(c-d)=(a-c)-(b-d) := by
  have reverse (x y z : Int) : x-(y-z)=x+(z-y) := by rw [Int.sub_eq_add_neg,diff]
  rw [reverse,reverse,subJoin,subJoin,comm b c]

def Increments (Q R : Int) (f g : Nat → Int) (N : Nat) :=
  ∀ i,i<N → (f (i+1)-f i)*R=(g (i+1)-g i)*Q

def Shift (Q R : Int) (q : 0<Q) (r : 0<R) (f g : Nat → Int) (N : Nat) :=
  ∃ s : Value,∀ i,i≤N → Same ⟨g i,R,r⟩ (add ⟨f i,Q,q⟩ s)

private theorem shift_eq {Q R u v : Int} {q : 0<Q} {r : 0<R} {s : Value} :
    Same ⟨v,R,r⟩ (add ⟨u,Q,q⟩ s) ↔ (v*Q-u*R)*s.d=s.v*(Q*R) := by
  dsimp only [Same,add,AdjacentSplice.plus]
  rw [subTimes,distributeLeft,←slide v,slide s.v,slide u, timesComm s.d R,←slide u,comm (u*R*s.d)]
  exact (minus_eq ..).symm

private theorem changes (Q R : Int) (f g : Nat → Int) (i : Nat) :
    (g (i+1)*Q-f (i+1)*R)-(g i*Q-f i*R) =
      (g (i+1)-g i)*Q-(f (i+1)-f i)*R := by
  rw [swap_sub,subTimes,subTimes]

/-- No numerical normalization and no common stock are assumed. -/
theorem gauge_iff (Q R : Int) (q : 0<Q) (r : 0<R) (f g : Nat → Int) (N : Nat) :
    Increments Q R f g N ↔ Shift Q R q r f g N := by
  constructor
  · intro h
    let z := fun i => g i*Q-f i*R
    have constant (i : Nat) (hi : i≤N) : z i=z 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have e : z (i+1)-z i=0 := by
          change (g (i+1)*Q-f (i+1)*R)-(g i*Q-f i*R)=0
          rw [changes,h i hi,diag]
        rw [(minus_eq ..).mp e,comm 0,Int.add_zero]
        exact ih (Nat.le_of_lt hi)
    refine ⟨⟨z 0,Q*R,mulPos q r⟩,?_⟩
    intro i hi
    apply shift_eq.mpr
    exact congrArg (fun x : Int=>x*(Q*R)) (constant i hi)
  rintro ⟨s,k⟩ i hi
  have a := shift_eq.mp (k i (Nat.le_of_lt hi))
  have b := shift_eq.mp (k (i+1) hi)
  have e : g (i+1)*Q-f (i+1)*R=g i*Q-f i*R := by
    have eq := b.trans a.symm
    rw [timesComm _ s.d,timesComm _ s.d] at eq
    exact anti (unscale s.pos (eq.symm ▸ refl _)) (unscale s.pos (eq ▸ refl _))
  have z := (changes Q R f g i).symm.trans (show
    (g (i+1)*Q-f (i+1)*R)-(g i*Q-f i*R)=0 by rw [e,diag])
  have u := (minus_eq ..).mp z
  rw [comm 0,Int.add_zero] at u
  exact u.symm

def Exact {G : Value → Value → Prop} {p : Native}
    (A : Table (Sat G) p) (Q : Int) (f : Nat → Int) :=
  ∀ i,i<p.last →
    (p.node (i+1)-p.node i)*A.val i*Q=(f (i+1)-f i)*(p.stock*A.S)

theorem exact_rigid {G : Value → Value → Prop} {p : Native} (A : Table (Sat G) p)
    (Q R : Int) (q : 0<Q) (r : 0<R) (f g : Nat → Int)
    (u : Exact A Q f) (v : Exact A R g) :
    Increments Q R f g p.last ∧ Shift Q R q r f g p.last := by
  have h : Increments Q R f g p.last := by
    intro i hi
    have a := congrArg (fun z : Int=>z*R) (u i hi)
    have b := congrArg (fun z : Int=>z*Q) (v i hi)
    dsimp only at a b
    simp only [slide,timesComm,switch] at a b
    have e := a.symm.trans b
    simp only [slide,timesComm,switch] at e
    have d := mulPos p.stockPos A.pos
    have l : (p.stock*A.S)*((f (i+1)-f i)*R)=(p.stock*A.S)*((g (i+1)-g i)*Q) := by
      simpa only [slide,timesComm,switch] using e
    exact anti (unscale d (l.symm ▸ refl _)) (unscale d (l ▸ refl _))
  exact ⟨h,(gauge_iff ..).mp h⟩

namespace Fixture
open MovingWindow (atom)
open PairedDriftFTC (unitGraph)

def grid : Native where
  stock := 1
  stockPos := positive 0
  last := 2
  node := Int.ofNat
  ordered := by
    intro i hi
    change i<2 at hi
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i => exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))

def tags : Table (Sat unitGraph) grid where
  S := 1
  pos := positive 0
  h := 1
  tag := Int.ofNat
  val := fun _=>1
  inside := fun i h=>⟨refl _,grid.ordered i h⟩
  mesh := by
    intro i h
    change i<2 at h
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i => exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
  valid := fun _ _=>⟨_,atom 1,rfl,rfl,rfl⟩

def f : Nat → Int := Int.ofNat
def g (i : Nat) : Int := if i<2 then 0 else 4

theorem shared_endpoint_not_shift :
    Ledger tags 1 1 f ∧ Ledger tags 1 2 g ∧ (f 2-f 0)*2=(g 2-g 0)*1 ∧
      ¬Shift 1 2 (positive 0) (positive 1) f g 2 := by
  have h (Q : Int) (r : Nat → Int) (p : Cell 1 1 Q 1 1 1 (r 1-r 0))
      (q : Cell 1 1 Q 1 1 1 (r 2-r 1)) : Ledger tags 1 Q r := by
    intro i hi
    change i<2 at hi
    cases i with
    | zero => exact p
    | succ i =>
      cases i with
      | zero => exact q
      | succ i => exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))
  refine ⟨h 1 f ?_ ?_,h 2 g ?_ ?_,rfl,?_⟩
  · unfold Cell f; decide
  · unfold Cell f; decide
  · unfold Cell g; decide
  · unfold Cell g; decide
  intro s
  have e := (gauge_iff 1 2 (positive 0) (positive 1) f g 2).mpr s 0 (by decide)
  exact (show (2:Int)≠0 by decide) e

#print axioms shared_endpoint_not_shift
end Fixture
#print axioms gauge_iff
#print axioms exact_rigid
end LedgerGaugeRigidity

