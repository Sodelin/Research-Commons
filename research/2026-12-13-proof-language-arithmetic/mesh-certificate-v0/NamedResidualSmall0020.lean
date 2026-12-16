import SymbolicResidual0015
import NamedLeadingTail0015
set_option autoImplicit false
namespace CoefficientPole.NamedResidualSmall0020
open ModulusZone (Value)
open MovingWindow (atom Near)
open AdjacentSplice (Same)
open RelationalTail (Family Late lower_cutoff)
open NamedGraph (constant)
open NamedContinuity (Center)
open FiniteQuotientModulus (Control horner)
open FiniteHornerModulus (eval)
open MasonGuardRational (E read)
open MasonGuardPacket (inverseStock)
open MasonGeneralRationalABC (Row)
open SymbolicShift0000 (expand slot)
open SymbolicResidual0015 (residual disp)
open MasonGuardBezout (intRow)
open NamedRootUniquenessInterface2225 (RootAt)
open SignedOrderCore (positive mulPos)
open EndpointMotion (add)
open OrientedCut (neg)
local notation "M" => RealLinear.mul
variable {a b : Value} {X : Family}

private theorem cc (c : Value) : Control (fun _ _ => c) a b := by
  have A := FiniteScalarModulus.major_bounds c
  refine ⟨⟨_,A.1,fun _ _ _ _ => A.2⟩,?_⟩
  intro j J
  have H : ¬RelationalTail.Sep j c c :=
    fun e => SignedOrderCore.noLt (SignedOrderCore.refl _) (RelationalTail.pos J e)
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨H,H⟩⟩

private theorem fst : Control (fun x _ => x) a b := by
  obtain ⟨N,P,B⟩ := CubicTiltFTC.major a b
  exact ⟨⟨N,P,fun x _ W _ => B x W⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ H _ => H⟩⟩

private theorem listControl (ls : List (List Int)) :
    Control (fun x y => eval (disp x y) (ls.map (E x))) a b := by
  induction ls with
  | nil => exact cc (atom 0)
  | cons p ps ih => exact ((fst.flip.sum fst.reflect).product ih).sum (horner (p.map atom))

theorem control (p : Row) (k : Nat) : Control (residual p k) a b :=
  (cc (inverseStock p)).product (listControl _)

theorem diagonal (p : Row) (k : Nat) (x : Value) :
    Same (residual p (k+1) x x) (NamedLeadingBivariate0010.suffix p 0 x x) := by
  apply CubicTiltFTC.prod (x:=inverseStock p) rfl
  change Same (eval (disp x x) (((expand p.num).take (k+1)).map (E x)))
    (eval (disp x x) ((expand p.num).map (E x)))
  have Z : (disp x x).v=0 := by
    simp only [disp,add,AdjacentSplice.plus,OrientedCut.neg]; rw [Int.neg_mul,Int.add_right_neg]
  cases expand p.num with
  | nil => rfl
  | cons c cs =>
    change Same (add (M (disp x x) (eval (disp x x) ((cs.take k).map (E x)))) (E x c))
      (add (M (disp x x) (eval (disp x x) (cs.map (E x)))) (E x c))
    simp [Same,add,AdjacentSplice.plus,RealLinear.mul,Z,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

/-- A centered pair need not be a synchronized approximation for the
    discarded polynomial itself to be arbitrarily small. No division by
    the displacement is made in this result. -/
theorem lateNear (p : Row) (k : Nat) (O : WindowSlope.le a b)
    (R : RootAt (intRow (slot p.num 0)) a b X) (j : Int) (J : 0<j) :
    ∃ i : Nat, ∀ u, Late (NamedBridge0005.joint a b (residual p (k+1)) X) i u →
      Near j u (atom 0) := by
  let q := SymbolicLeadingReceipt0000.stockSlot p 0
  have Q : RootAt q a b X :=
    (NamedDerivativeOrder2320.arbitraryStock q).mpr R
  let f := residual p (k+1)
  have C := NamedBridge0005.cauchy (control (a:=a) (b:=b) p (k+1)) R.1.1
  have J2 := mulPos (positive 1) J
  obtain ⟨i,I⟩ := C (2*j) J2
  obtain ⟨m,A⟩ := Q.2.1 (2*j) J2
  obtain ⟨n,B⟩ := Q.2.2 (2*j) J2
  let t := i+m+n
  have it : i≤t := Nat.le_trans (Nat.le_add_right i m) (Nat.le_add_right (i+m) n)
  have mt : m≤t := Nat.le_trans (Nat.le_add_left m i) (Nat.le_add_right (i+m) n)
  have nt : n≤t := Nat.le_add_left n (i+m)
  obtain ⟨x,L,U,G⟩ := NamedContinuity.approximate O R.1 (positive t)
  have V : Late (BernsteinLocalMargin2140.namedImage q a b X) t (read q x) :=
    ⟨t,Nat.le_refl _,x,⟨L,U⟩,G,rfl⟩
  have W : Late (NamedBridge0005.joint a b f X) t (f x x) :=
    ⟨t,Nat.le_refl _,x,x,⟨L,U⟩,⟨L,U⟩,G,G,rfl⟩
  have H : Same (f x x) (read q x) :=
    AdjacentSplice.same_trans (diagonal p k x)
      (AdjacentSplice.same_trans (NamedLeadingBivariate0010.diagonal p 0 x)
        (MasonGuardPacket.readPacket q x))
  have T : Near (2*j) (f x x) (atom 0) :=
    ⟨fun e => B _ _ ⟨n,Nat.le_refl _,rfl⟩ (lower_cutoff nt V) (GaugeReplay.carrySep H rfl e),
     fun e => A _ _ (lower_cutoff mt V) ⟨m,Nat.le_refl _,rfl⟩ (GaugeReplay.carrySep rfl H e)⟩
  refine ⟨t,fun y Y => ?_⟩
  have H₁ := I _ _ (lower_cutoff it W) (lower_cutoff it Y)
  have H₂ := I _ _ (lower_cutoff it Y) (lower_cutoff it W)
  exact ⟨fun e => (RelationalTail.split e (f x x)).elim H₁ T.1,
    fun e => (RelationalTail.split e (f x x)).elim T.2 H₂⟩

#print axioms control
#print axioms diagonal
#print axioms lateNear
end CoefficientPole.NamedResidualSmall0020
