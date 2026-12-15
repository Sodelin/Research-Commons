import BracketRootInterface1915
set_option autoImplicit false
namespace LocalBracketRoot
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Sep Late)
open MovingWindow (atom Near)
open WindowSlope (le)
open NamedGraph (image Agree constant)
open BracketRootInterface
open PoleFixture (In)

theorem root_on {f : Value → Value} (B : Packet f)
    (continuous : ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
      ∀ x y : Value, Name B 0 x → Name B 0 y → Near m x y → Near k (f x) (f y)) :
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
    have lift (y : Value) (Y : Name B i y) : Name B 0 y :=
      late_bounds (show Late (Name B) 0 y from ⟨i,Nat.zero_le _,Y⟩)
    have X' := late_bounds X
    exact ⟨fun h=> (T _ _ (lift _ L) (lift _ X') (near_inside M W L X')).1 (CutMesh.left K A h),
      fun h=> (T _ _ (lift _ X') (lift _ R) (near_inside M W X' R)).1 (CutMesh.right K D h)⟩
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


theorem program_root {f : RationalProgram.Form} (B : Packet (RationalProgram.eval f))
    (H : RationalProgram.Safe (B.lo 0) (B.hi 0) f) :
    CutShape.IsCut (Name B) ∧
      Agree (image (fun x y=> y=RationalProgram.eval f x) (Name B)) (constant (atom 0)) := by
  apply root_on B
  intro k K
  obtain ⟨M,W⟩ := RationalProgram.modulus H K
  exact ⟨_,M,fun x y X Y N=>W x y X Y N⟩

#print axioms root_on
#print axioms program_root
end LocalBracketRoot
