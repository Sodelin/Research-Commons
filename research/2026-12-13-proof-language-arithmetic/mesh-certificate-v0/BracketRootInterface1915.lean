import PellCompletedEvenRoot1910
set_option autoImplicit false
namespace BracketRootInterface
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Sep Late)
open MovingWindow (atom Near)
open WindowSlope (le)
open NamedGraph (image Agree constant)

structure Packet (f : Value → Value) where
  lo : Nat → Value
  hi : Nat → Value
  ordered : ∀ i, le (lo i) (hi i)
  nested : ∀ i j, i ≤ j → le (lo i) (lo j) ∧ le (hi j) (hi i)
  narrows : ∀ k : Int, 0 < k → ∃ i, ¬Sep k (lo i) (hi i)
  flank : ∀ i, (f (lo i)).v ≤ 0 ∧ 0 ≤ (f (hi i)).v

def Name {f : Value → Value} (B : Packet f) : Family :=
  fun i x => le (B.lo i) x ∧ le x (B.hi i)

theorem le_refl (x : Value) : le x x := Int.le_refl _

private theorem trans {x y z : Value} (h : le x y) (q : le y z) : le x z := by
  open SignedOrderCore PairArithmetic in
  have v := scale z.pos h
  have w := scale x.pos q
  apply unscale y.pos
  simp only [slide,switch,timesComm] at v w ⊢
  exact tri v w

theorem late_bounds {f : Value → Value} {B : Packet f} {x : Value} {i : Nat}
    (X : Late (Name B) i x) : Name B i x := by
  obtain ⟨j,jI,L,R⟩ := X
  obtain ⟨A,D⟩ := B.nested i j jI
  exact ⟨trans A L,trans R D⟩

theorem near_inside {f : Value → Value} {B : Packet f} {i : Nat} {k : Int}
    {x y : Value} (K : 0<k) (W : ¬Sep k (B.lo i) (B.hi i))
    (X : Name B i x) (Y : Name B i y) : Near k x y :=
  ⟨fun h=> W (CutMesh.right K Y.2 (CutMesh.left K X.1 h)),
   fun h=> W (CutMesh.right K X.2 (CutMesh.left K Y.1 h))⟩

theorem supplied {f : Value → Value} (B : Packet f) : Supply (Name B) :=
  fun n=>⟨B.lo n,n,Nat.le_refl _,le_refl _,B.ordered _⟩

theorem cauchy {f : Value → Value} (B : Packet f) : Cauchy (Name B) := by
  intro k K
  obtain ⟨i,W⟩ := B.narrows k K
  exact ⟨i,fun _ _ X Y=> (near_inside K W (late_bounds X) (late_bounds Y)).2⟩

theorem root {f : Value → Value} (B : Packet f)
    (continuous : ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
      ∀ x y : Value, Near m x y → Near k (f x) (f y)) :
    CutShape.IsCut (Name B) ∧ Agree (image (fun x y=> y=f x) (Name B)) (constant (atom 0)) := by
  refine ⟨CleanCut.cut (supplied B) (cauchy B), ?_⟩
  have Z (k : Int) (K : 0<k) : ∃ i, ∀ x, Late (Name B) i x →
      Near k (atom 0) (f x) := by
    obtain ⟨m,M,T⟩ := continuous k K
    obtain ⟨i,W⟩ := B.narrows m M
    refine ⟨i,fun x X=>?_⟩
    have L : Name B i (B.lo i) := ⟨le_refl _,B.ordered i⟩
    have R : Name B i (B.hi i) := ⟨B.ordered i,le_refl _⟩
    have A : le (f (B.lo i)) (atom 0) := by
      change (f (B.lo i)).v * 1 ≤ 0 * (f (B.lo i)).d
      simpa only [Int.mul_one,Int.zero_mul] using (B.flank i).1
    have D : le (atom 0) (f (B.hi i)) := by
      change 0 * (f (B.hi i)).d ≤ (f (B.hi i)).v * 1
      simpa only [Int.mul_one,Int.zero_mul] using (B.flank i).2
    exact ⟨fun h=> (T _ _ (near_inside M W L (late_bounds X))).1 (CutMesh.left K A h),
      fun h=> (T _ _ (near_inside M W (late_bounds X) R)).1 (CutMesh.right K D h)⟩
  constructor
  · intro k K
    obtain ⟨i,H⟩ := Z k K
    refine ⟨i,?_⟩
    rintro _ _ ⟨j,J,x,X,rfl⟩ ⟨l,L,rfl⟩
    exact (H x ⟨j,J,X⟩).1
  · intro k K
    obtain ⟨i,H⟩ := Z k K
    refine ⟨i,?_⟩
    rintro _ _ ⟨l,L,rfl⟩ ⟨j,J,x,X,rfl⟩
    exact (H x ⟨j,J,X⟩).2

#print axioms cauchy
#print axioms root
end BracketRootInterface
