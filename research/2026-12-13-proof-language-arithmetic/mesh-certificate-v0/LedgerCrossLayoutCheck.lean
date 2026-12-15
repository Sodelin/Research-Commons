import LedgerPointwiseCert
set_option autoImplicit false
namespace LedgerCrossLayoutCheck
open CoordinateStocks (Native SameInterval lift liftOther)
open AdjacentSplice (Same read)
open ArbitraryTag (Table)
open LedgerOverlayBridge (Compatible exact_read)
open OverlayGeometry (mass overlap)
open SignedOrderCore PairArithmetic

private theorem andElim {a b : Bool} (e : (a && b)=true) : a=true ∧ b=true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion e)
  | true => exact ⟨rfl,e⟩

private theorem andIntro {a b : Bool} (x : a=true) (y : b=true) : (a && b)=true := by
  rw [x]
  exact y

def allBefore (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allBefore f n && f n

private theorem all_iff (f : Nat → Bool) (n : Nat) :
    allBefore f n=true ↔ ∀ i,i<n → f i=true := by
  induction n with
  | zero =>
    exact ⟨fun _ i h=>False.elim (Nat.not_lt_zero i h),fun _=>rfl⟩
  | succ n ih =>
    constructor
    · intro h i hi
      obtain ⟨l,r⟩ := andElim h
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl e => exact e.symm ▸ r
      | inr e => exact ih.mp l i e
    intro h
    exact andIntro (ih.mpr (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self _))))
      (h n (Nat.lt_succ_self _))

def sameExtent (p q : Native) : Bool :=
  decide (p.node 0*q.stock=q.node 0*p.stock) &&
  decide (p.node p.last*q.stock=q.node q.last*p.stock)

theorem extent_iff {p q : Native} : sameExtent p q=true ↔ SameInterval p q := by
  constructor
  · intro e
    obtain ⟨l,r⟩ := andElim e
    exact ⟨of_decide_eq_true l,of_decide_eq_true r⟩
  rintro ⟨l,r⟩
  exact andIntro
    (decide_eq_true (show p.node 0*q.stock=q.node 0*p.stock from l))
    (decide_eq_true (show p.node p.last*q.stock=q.node q.last*p.stock from r))

/-- Geometric overlap on product stock, valid to compute even before
    checking the enclosing interval. No common mesh constructed. -/
def rawMass (p q : Native) (i j : Nat) : Int :=
  overlap (p.node i*q.stock) (p.node (i+1)*q.stock)
    (q.node j*p.stock) (q.node (j+1)*p.stock)

private theorem same_mass {p q : Native} (s : SameInterval p q) (i j : Nat) :
    rawMass p q i j=mass (lift p q) (liftOther p q s) i j := rfl

variable {G H : ModulusZone.Value → ModulusZone.Value → Prop} {p q : Native}

def pair (A : Table G p) (B : Table H q) (i j : Nat) : Bool :=
  if 0<rawMass p q i j then decide (A.val i*B.S=B.val j*A.S) else true

private theorem pair_iff (A : Table G p) (B : Table H q) (i j : Nat) :
    pair A B i j=true ↔ (0<rawMass p q i j → A.val i*B.S=B.val j*A.S) := by
  unfold pair
  split
  · next h => exact ⟨fun d _=>of_decide_eq_true d,fun e=>decide_eq_true (e h)⟩
  next h => exact ⟨fun _ z=>False.elim (h z),fun _=>rfl⟩

def check (A : Table G p) (B : Table H q) : Bool :=
  sameExtent p q && allBefore (fun i=> allBefore (pair A B i) q.last) p.last

/-- Complete exact test of pointwise compatibility for arbitrary layouts,
    with mismatched spans rejected instead of silently cropped. -/
theorem check_iff (A : Table G p) (B : Table H q) :
    check A B=true ↔ ∃ s : SameInterval p q, Compatible s A B := by
  constructor
  · intro yes
    obtain ⟨ex,edges⟩ := andElim yes
    have s := extent_iff.mp ex
    refine ⟨s,?_⟩
    intro i hi j hj pos
    have row := (all_iff _ _).mp edges i hi
    have hit := (all_iff _ _).mp row j hj
    exact (pair_iff A B i j).mp hit ((same_mass s i j).symm ▸ pos)
  rintro ⟨s,compatible⟩
  apply andIntro (extent_iff.mpr s)
  apply (all_iff _ _).mpr
  intro i hi
  apply (all_iff _ _).mpr
  intro j hj
  exact (pair_iff A B i j).mpr (fun e=>compatible i hi j hj (same_mass s i j ▸ e))

theorem preserves (A : Table G p) (B : Table H q) (h : check A B=true) :
    Same (read A) (read B) := by
  obtain ⟨s,c⟩ := (check_iff A B).mp h
  exact exact_read s A B c

namespace Pulse
open LedgerCheckerTagGap (L R)
theorem discriminates : sameExtent LedgerGaugeRigidity.Fixture.grid LedgerGaugeRigidity.Fixture.grid=true ∧
    Same (read L) (read R) ∧ check L R=false := by
  exact ⟨rfl,rfl,by decide⟩

#print axioms discriminates
end Pulse

namespace DifferentLayout
open LedgerGaugeRigidity.Fixture (grid)
def coarse : Native :=
  { stock := 2, stockPos:=positive 1, last:=1, node:=fun i=>if i=0 then 0 else 4
    ordered:=fun i h=>by
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      exact (show (0:Int)≤4 by decide) }

def fine : Table (fun _ y=>y.v=y.d) grid :=
  { S:=1,pos:=positive 0,h:=1,tag:=grid.node,val:=fun _=>1
    inside:=fun i h=>⟨refl _,grid.ordered i h⟩
    mesh:=LedgerGaugeRigidity.Fixture.tags.mesh,valid:=fun _ _=>rfl }

def wide : Table (fun _ y=>y.v=y.d) coarse :=
  { S:=3,pos:=positive 2,h:=4,tag:=fun _=>2,val:=fun _=>3
    inside:=fun i h=>by
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      exact ⟨(show (0:Int)≤2 by decide),(show (2:Int)≤4 by decide)⟩
    mesh:=fun i h=>by
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      exact (show (4:Int)≤4 from refl _)
    valid:=fun _ _=>rfl }

theorem accepts : grid.last≠coarse.last ∧ check fine wide=true :=
  ⟨by decide,by decide⟩

#print axioms accepts
end DifferentLayout

#print axioms extent_iff
#print axioms check_iff
#print axioms preserves
end LedgerCrossLayoutCheck
