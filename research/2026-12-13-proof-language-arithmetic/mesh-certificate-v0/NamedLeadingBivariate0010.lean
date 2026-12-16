import NamedBridge0005
import SymbolicLeadingReceipt0000
set_option autoImplicit false
namespace CoefficientPole.NamedLeadingBivariate0010
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open MasonGuardPacket (coefficients inverseStock readPacket)
open FiniteHornerModulus (eval)
open FiniteQuotientModulus (Control horner)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore PairArithmetic
open RationalProgram (Away inv inv_box inv_near)
open SymbolicShift0000 (expand slot)
open SymbolicLeadingReceipt0000 (stockSlot)
open FiniteScalarModulus (major major_bounds)
open NamedContinuity (Center)
open RelationalTail (Family Supply Late Cauchy)
open NamedGraph (Agree)
open WindowOscillation (InWindow)
local notation "M" => RealLinear.mul
variable {a b : Value}

private theorem const (c : Value) : Control (fun _ _ => c) a b := by
  refine ⟨⟨major c,(major_bounds c).1,fun _ _ _ _ => (major_bounds c).2⟩,?_⟩
  intro j J
  have H : ¬RelationalTail.Sep j c c := fun e => noLt (refl _) (RelationalTail.pos J e)
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨H,H⟩⟩

private theorem fst : Control (fun x _ => x) a b := by
  obtain ⟨N,P,B⟩ := CubicTiltFTC.major a b
  exact ⟨⟨N,P,fun x _ X _ => B x X⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ H _ => H⟩⟩

def suffix (p : Row) (k : Nat) (x y : Value) : Value :=
  M (inverseStock p) (eval (add y (neg x)) (((expand p.num).drop k).map (E x)))

private theorem listControl (ls : List (List Int)) :
    Control (fun x y => eval (add y (neg x)) (ls.map (E x))) a b := by
  induction ls with
  | nil => exact const (atom 0)
  | cons p ps ih =>
    have D := (fst (a:=a) (b:=b)).flip.sum ((fst (a:=a) (b:=b)).reflect)
    exact (D.product ih).sum (horner (p.map atom))

theorem suffixControl (p : Row) (k : Nat) : Control (suffix p k) a b :=
  (const (inverseStock p)).product (listControl _)

private theorem invControl {F : Value → Value → Value} (B : Control F a b) {n : Int}
    (P : 0<n) (G : ∀ x y, InWindow x a b → InWindow y a b → Away n (F x y)) :
    Control (fun x y => inv (F x y)) a b := by
  refine ⟨⟨n,P,fun x y X Y => inv_box P (G x y X Y)⟩,?_⟩
  intro k K
  obtain ⟨j,J,T⟩ := B.near (k*(n*n)) (mulPos K (mulPos P P))
  exact ⟨j,J,fun x y u v X Y U V H Q => inv_near P (G x y X Y) (G u v U V)
    (T x y u v X Y U V H Q)⟩

def leading (p q : Row) (k : Nat) (x y : Value) : Value :=
  M (eval y (coefficients p)) (inv (suffix q k x y))

theorem leadingControl (p q : Row) (k : Nat) {n : Int} (P : 0<n)
    (G : ∀ x y, InWindow x a b → InWindow y a b → Away n (suffix q k x y)) :
    Control (leading p q k) a b :=
  (horner (coefficients p)).flip.product (invControl (suffixControl q k) P G)

private theorem headAtZero (x : Value) (ls : List (List Int)) (k : Nat) (z : Value)
    (Z : z.v=0) : Same (eval z ((ls.drop k).map (E x))) (E x (ls[k]?.getD [])) := by
  induction ls generalizing k with
  | nil => cases k <;> rfl
  | cons p ps ih =>
    cases k with
    | zero =>
      change Same (add (M z (eval z (ps.map (E x)))) (E x p)) (E x p)
      simp [Same,add,AdjacentSplice.plus,RealLinear.mul,Z,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    | succ k => exact ih k

theorem diagonal (p : Row) (k : Nat) (x : Value) :
    Same (suffix p k x x) (eval x (coefficients (stockSlot p k))) := by
  apply same_trans _ (readPacket (stockSlot p k) x).symm
  apply CubicTiltFTC.prod (show Same (inverseStock p) (inverseStock (stockSlot p k)) from rfl)
  apply headAtZero
  simp only [add,AdjacentSplice.plus,OrientedCut.neg]; rw [Int.neg_mul,Int.add_right_neg]

theorem leadingDiagonal (p q : Row) (k : Nat) (x : Value) :
    Same (leading p q k x x) (QuotientPacket.val (coefficients p) (coefficients (stockSlot q k)) x) :=
  CubicTiltFTC.prod rfl (WindowPacket.inv_same (diagonal q k x))

/-- The controlled bivariate extension has the stocked diagonal completed name.
    An identification with the original punctured normalized quotient is separate. -/
theorem leadingCompletion (p q : Row) (k : Nat) {n : Int} (P : 0<n)
    (G : ∀ x y, InWindow x a b → InWindow y a b → Away n (suffix q k x y))
    {X Y : Family} (H : Center a b X) (S : Supply Y)
    (I : ∀ i v, Y i v → NamedBridge0005.joint a b (leading p q k) X i v) :
    Cauchy Y ∧ Agree Y (ReducedCompletionAgreement2330.raw p (stockSlot q k) a b X) := by
  obtain ⟨_,C,A,B⟩ := NamedBridge0005.complete H (leadingControl p q k P G) S I
  refine ⟨C,?_,?_⟩
  · intro j J
    obtain ⟨i,T⟩ := A j J
    refine ⟨i,?_⟩
    rintro v _ U ⟨s,L,x,W,K,rfl⟩ E
    exact T v _ U ⟨s,L,x,W,K,rfl⟩ (GaugeReplay.carrySep (leadingDiagonal p q k x).symm rfl E)
  · intro j J
    obtain ⟨i,T⟩ := B j J
    refine ⟨i,?_⟩
    rintro _ v ⟨s,L,x,W,K,rfl⟩ U E
    exact T _ v ⟨s,L,x,W,K,rfl⟩ U (GaugeReplay.carrySep rfl (leadingDiagonal p q k x).symm E)

theorem tailGuard (q : Row) (k : Nat) {n : Int} (P : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    {X : Family} (O : WindowSlope.le a b) (H : Center a b X) :
    ∃ i : Nat, ∀ v, Late (NamedBridge0005.joint a b (suffix q k) X) i v → Away (2*n) v := by
  have C := NamedBridge0005.cauchy (suffixControl (a:=a) (b:=b) q k) H.1
  have N := mulPos (positive 1) P
  obtain ⟨i,T⟩ := C (2*n) N
  obtain ⟨x,L,U,Q⟩ := NamedContinuity.approximate O H (positive i)
  have D : Late (NamedBridge0005.joint a b (suffix q k) X) i (suffix q k x x) :=
    ⟨i,Nat.le_refl _,x,x,⟨L,U⟩,⟨L,U⟩,Q,Q,rfl⟩
  have A := SquarefreeGuardTransfer.same_away P (diagonal q k x).symm
      (BernsteinNamedFTC2145.transfer P G x ⟨L,U⟩)
  have far : RationalProgram.far (2*n) (suffix q k x x) = true := by
    apply decide_eq_true
    rcases A with A|A
    · exact .inl (by simpa only [Int.mul_assoc] using scale (positive 1) A)
    · exact .inr (by simpa only [Int.mul_assoc] using scale (positive 1) A)
  exact ⟨i,fun v V => RationalProgram.protect far ⟨T v _ V D,T _ v D V⟩⟩

#print axioms suffixControl
#print axioms leadingControl
#print axioms leadingDiagonal
#print axioms leadingCompletion
#print axioms tailGuard
end CoefficientPole.NamedLeadingBivariate0010
