import NamedRootPointPanel2235
import RawConstantFast2205
set_option autoImplicit false
namespace CoefficientPole.ConstantRootPanel2240
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open ListDegree (lastDegree)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open RelationalTail (Family Sep)
open NamedGraph (constant Agree)
open NamedContinuity (Center)
open NamedRootPanel2235 (Panel)
open NamedRootUniquenessInterface2225 (RootAt Isolated)
open PolynomialDecisionNamed2200 (NamedRoot)
open PoleFixture (In)
open SignedOrderCore

theorem noRoot (p : Row) (a b : Value) (O : le a b) (H : lastDegree p.num=some 0) :
    ¬NamedRoot p a b :=
  (PolynomialDecisionNamed2200.exact p a b O).mpr
    ⟨RawConstantFast2205.budget p,Int.ofNat_lt.mpr (Nat.zero_lt_succ _),
      (RawConstantFast2205.guarded p H a b O).1⟩

theorem allReadsZero (p : Row) (H : lastDegree p.num=none) (x : Value) :
    (read p x).v=0 := by
  have T := ListDegree.last_spec p.num
  rw [H] at T
  exact MasonBasisCoverage.allZeroReads p ((MasonBasisCoverage.fail_exact _).mpr T) x

theorem everyRational (p : Row) (a b : Value) (H : lastDegree p.num=none) :
    ∀ x, In a b x → RootAt p a b (constant x) :=
  fun x I => ⟨BernsteinLocalMargin2140.rationalCenter I,
    BernsteinConstantZero2200.rational_named_zero p a b x I (allReadsZero p H x)⟩

theorem pointName {a b : Value} {X : Family} (O : le a b) (E : Same a b) (C : Center a b X) :
    Agree (constant a) X := by
  have app (k : Int) (K : 0<k) : MetricChart.Close k X (constant a) := by
    obtain ⟨x,L,R,n,P⟩ := NamedContinuity.approximate O C K
    have U := GaugeReplay.carryLe rfl E.symm R
    have A : Same x a := Int.le_antisymm U L
    refine ⟨n,?_⟩
    rintro t y Y ⟨_,_,rfl⟩
    have M := P t x Y ⟨n,Nat.le_refl _,rfl⟩
    exact ⟨fun S => M.1 (GaugeReplay.carrySep rfl A.symm S),
      fun S => M.2 (GaugeReplay.carrySep A.symm rfl S)⟩
  constructor <;> intro k K <;> obtain ⟨n,S⟩ := app k K
  · exact ⟨n,fun _ _ A B => (S _ _ B A).1⟩
  · exact ⟨n,fun _ _ A B => (S _ _ A B).2⟩

theorem zeroPoint (p : Row) (a b : Value) (O : le a b)
    (H : lastDegree p.num=none) (E : Same a b) : Isolated p a b :=
  ⟨constant a,everyRational p a b H a ⟨Int.le_refl _,O⟩,
    fun _ C => pointName O E C.1⟩

private theorem constantsDistinct {a b : Value} (W : lt a b) :
    ¬Agree (constant a) (constant b) := by
  intro E
  have K := mulPos a.pos b.pos
  obtain ⟨n,T⟩ := E.2 _ K
  apply T b a ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩
  have A := scale K (show 1≤b.v*a.d-a.v*b.d from (gap _ _).mp W)
  simpa only [Int.mul_one] using A

theorem noPanel (p : Row) (a b : Value)
    (H : lastDegree p.num=none) (W : lt a b) (T : Panel p a b) : False := by
  have O : le a b := Int.le_of_lt W
  cases T with
  | empty _ N =>
    have A := everyRational p a b H a ⟨Int.le_refl _,O⟩
    exact N ⟨_,A.1,A.2⟩
  | isolated _ I =>
    obtain ⟨X,I,U⟩ := I
    have A := U (constant a) (everyRational p a b H a ⟨Int.le_refl _,O⟩)
    have B := U (constant b) (everyRational p a b H b ⟨O,Int.le_refl _⟩)
    exact constantsDistinct W (NamedGraph.trans I.1.1 ⟨A.2,A.1⟩ B)
  | split _ _ _ U _ _ _ _ => exact U (allReadsZero p H _)

inductive Outcome (p : Row) (a b : Value) where
  | finite (T : Panel p a b)
  | all (roots : ∀ x, In a b x → RootAt p a b (constant x))
      (impossible : Panel p a b → False)
  | other (degree : Nat) (positive : 0<degree) (exactDegree : lastDegree p.num=some degree)

def dispatch (p : Row) (a b : Value) (O : le a b) : Outcome p a b :=
  match H : lastDegree p.num with
  | some 0 => .finite (.empty O (noRoot p a b O H))
  | some (n+1) => .other (n+1) (Nat.zero_lt_succ _) H
  | none =>
    if W : a.v*b.d < b.v*a.d then
      .all (everyRational p a b H) (noPanel p a b H W)
    else
      .finite (.isolated O (zeroPoint p a b O H (Int.le_antisymm O (Int.le_of_not_gt W))))

def label {p : Row} {a b : Value} : Outcome p a b → String × Nat
  | .finite T => ("finite",NamedRootPanel2235.stock T)
  | .all _ _ => ("all",0)
  | .other n _ _ => ("other",n)

def fixtureRow (cs : List Int) : Row := ⟨cs,-5,by decide⟩
private def L : Value := ⟨1,2,by decide⟩
private def R : Value := ⟨2,4,by decide⟩
private def B : Value := ⟨1,1,by decide⟩
#eval label (dispatch (fixtureRow [2,0,0]) L B (by decide))
#eval label (dispatch (fixtureRow [0,0,0]) L R (by decide))
#eval label (dispatch (fixtureRow [0,0,0]) L B (by decide))
#eval label (dispatch (fixtureRow [1,1]) L B (by decide))

#print axioms dispatch
#print axioms noRoot
#print axioms pointName
#print axioms noPanel
end CoefficientPole.ConstantRootPanel2240
