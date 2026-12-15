import BernsteinRawUniform2135
import BernsteinExactPrunedGate2140
set_option autoImplicit false
namespace CoefficientPole.BernsteinPathMargin2310
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinDirectScale2120 (degree controls)
open BernsteinEnvelope2105 (descend cap Bound)
open BernsteinGap2130 (diff)
open BernsteinLeafMinimum (rowMin)
open BernsteinDyadicEndpoint2130 (lift)
open BernsteinRawUniform2135 (affine encoded same_margin)
open CompactEagerFTC (compact)
open WindowBernsteinAlias (widthStock)
open BernsteinGeneric2035 (eval)

theorem mass (path : List Bool) : (lift path 1 0).1+(lift path 1 0).2=(2:Int)^path.length := by
  simpa only [Int.add_zero,Int.mul_one] using
    (BernsteinDyadicEndpoint2130.mass path 1 0 (by decide) (by decide)).2.2

def pivot (a b : Value) (path : List Bool) : Value :=
  affine a b (lift path 1 0).1 (lift path 1 0).2 (by rw [mass]; exact Int.pow_pos (by decide))

theorem pivotInside (a b : Value) (path : List Bool) (W : 0<BernsteinWindow.gap a b) :
    PoleFixture.In a b (pivot a b path) := by
  have L := BernsteinDyadicEndpoint2130.mass path 1 0 (by decide) (by decide)
  exact BernsteinRawUniform2135.affine_in a b _ _ L.1 L.2.1 _ W

theorem endpointExact (d : Nat) (c : Nat → Int) (path : List Bool) :
    descend d c path 0 = eval c (lift path 1 0).1 (lift path 1 0).2 d := by
  rw [←BernsteinDyadicEndpoint2130.anchor d (descend d c path), BernsteinDyadicEndpoint2130.transport]

theorem positiveAt (d : Nat) (c : Nat → Int) (m q D : Int)
    (Q : 0<q) (N : 0≤D) (G : ∀ i, i≤d → -D≤diff c i)
    (path : List Bool) (H : m*((2:Int)^path.length)^(d+1) ≤ q*descend (d+1) c path 0)
    (W : ((d+1:Nat):Int)*D*q < m*(2:Int)^path.length) :
    0<rowMin (descend (d+1) c path) (d+1) := by
  let f : Int := ((2:Int)^d)^path.length
  have F : 0<f := Int.pow_pos (Int.pow_pos (by decide))
  have Z : 0≤f*D := Int.mul_nonneg (Int.le_of_lt F) N
  have L (i : Nat) (I : i<d+1) : descend (d+1) c path i - descend (d+1) c path (i+1) ≤ f*D := by
    have T := BernsteinGap2130.lowerPath path G i (Nat.le_of_lt_succ I)
    change -(f*D) ≤ descend (d+1) c path (i+1)-descend (d+1) c path i at T
    omega
  have B := BernsteinEndpointAudit2130.rowFloor (d+1) (descend (d+1) c path) (f*D) Z L
  have R : ((d+1:Nat):Int)*(f*D)<descend (d+1) c path 0 := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt Q)
    apply Int.lt_of_lt_of_le _ H
    rw [BernsteinMarginCompleteness2130.power_bridge,←Int.mul_assoc m]
    rw [show q*(((d+1:Nat):Int)*(f*D)) = ((d+1:Nat):Int)*D*q*f by ac_rfl]
    exact Int.mul_lt_mul_of_pos_right W F
  omega

theorem fromBudget (e : Nat) (c : Nat → Int) (m q : Int) (M' : 0<m) (Q : 0<q)
    (path : List Bool) (D : BernsteinMarginCompleteness2130.depthFor e c m q ≤ path.length)
    (A : m*((2:Int)^path.length)^e ≤ q*descend e c path 0) :
    0<rowMin (descend e c path) e := by
  cases e with
  | zero =>
    change _ ≤ q*descend 0 c path 0 at A
    rw [Int.pow_zero,Int.mul_one] at A
    have P : 0<q*descend 0 c path 0 := Int.lt_of_lt_of_le M' A
    change 0<descend 0 c path 0
    apply Int.lt_of_not_ge
    intro T
    exact (Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt Q) T)) P
  | succ e =>
    let g := cap (diff c) e
    have B := BernsteinEnvelope2105.initial (diff c) e
    have Z := B 0 (Nat.zero_le _)
    have G : 0≤g := by change -g≤diff c 0 ∧ diff c 0≤g at Z; omega
    have F := BernsteinDepthBudget2130.bound (e+1) g q m M'
    change BernsteinDepthBudget2130.depth (e+1) g q m≤path.length at D
    have J : (2:Int)^BernsteinDepthBudget2130.depth (e+1) g q m ≤ (2:Int)^path.length := by
      simpa only [Nat.add_sub_of_le D] using
        BernsteinDepthBudget2130.grow (BernsteinDepthBudget2130.depth (e+1) g q m)
          (path.length-BernsteinDepthBudget2130.depth (e+1) g q m)
    exact positiveAt e c m q g Q G (fun i I => (B i I).1) path A
      (Int.lt_of_lt_of_le F (Int.mul_le_mul_of_nonneg_left J (Int.le_of_lt M')))


def budget (p : Row) (a b : Value) (m q : Int) : Nat :=
  BernsteinMarginCompleteness2130.depthFor (degree p) (controls p a b)
    (m*widthStock (compact p) a b) q

theorem computed (p : Row) (a b : Value) (m q : Int) (M : 0<m) (Q : 0<q)
    (path : List Bool) (D : budget p a b m q≤path.length)
    (H : m*(read p (pivot a b path)).d ≤ q*(read p (pivot a b path)).v) :
    0<rowMin (descend (degree p) (controls p a b) path) (degree p) := by
  let c := controls p a b
  let e := degree p
  let E := widthStock (compact p) a b
  have EP : 0<E := WindowBernsteinAlias.positive (CompactEagerFTC.positive p) a b
  have S : 0<(lift path 1 0).1+(lift path 1 0).2 := by rw [mass]; exact Int.pow_pos (by decide)
  have A := (same_margin (BernsteinRawUniform2135.affine_alias p a b _ _ S) m q).mpr H
  change m*(E*((lift path 1 0).1+(lift path 1 0).2)^e) ≤
    q*eval c (lift path 1 0).1 (lift path 1 0).2 e at A
  rw [mass,←endpointExact e c path,←Int.mul_assoc] at A
  change 0<rowMin (descend e c path) e
  have M' : 0<m*E := Int.mul_pos M EP
  change BernsteinMarginCompleteness2130.depthFor e c (m*E) q≤path.length at D
  exact fromBudget e c (m*E) q M' Q path D A


def accept (p : Row) (a b : Value) (path : List Bool) : Bool :=
  BernsteinExactPrunedGate2140.gate (degree p) 1 0 (descend (degree p) (controls p a b) path)

theorem acceptOfPivot (p : Row) (a b : Value) (m q : Int) (M : 0<m) (Q : 0<q)
    (path : List Bool) (D : budget p a b m q≤path.length)
    (H : m*(read p (pivot a b path)).d ≤ q*(read p (pivot a b path)).v) :
    accept p a b path=true :=
  (BernsteinExactPrunedGate2140.exact _ _ _ _).mpr (Int.add_one_le_of_lt (computed p a b m q M Q path D H))

theorem paired (p d : Row) (a b : Value) (m q m' q' : Int)
    (M : 0<m) (Q : 0<q) (M' : 0<m') (Q' : 0<q') (path : List Bool)
    (B : max (budget p a b m q) (budget d a b m' q') ≤ path.length)
    (H : m*(read p (pivot a b path)).d ≤ q*(read p (pivot a b path)).v ∨
         m'*(read d (pivot a b path)).d ≤ q'*(read d (pivot a b path)).v) :
    (accept p a b path || accept d a b path)=true := by
  rw [Bool.or_eq_true]
  exact H.elim (fun P => .inl (acceptOfPivot p a b m q M Q path (Nat.le_trans (Nat.le_max_left ..) B) P))
    (fun P => .inr (acceptOfPivot d a b m' q' M' Q' path (Nat.le_trans (Nat.le_max_right ..) B) P))


theorem liftLinear (path : List Bool) (u v : Int) :
    (lift path u v).1=u*(lift path 1 0).1+v*(lift path 0 1).1 ∧
    (lift path u v).2=u*(lift path 1 0).2+v*(lift path 0 1).2 := by
  induction path with
  | nil => simp [lift]
  | cons z zs ih =>
    cases z <;> simp only [lift,Bool.false_eq_true,if_false,if_true]
    · refine ⟨ih.1,?_⟩
      rw [ih.1,ih.2]
      simp only [Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      omega
    · refine ⟨?_,ih.2⟩
      rw [ih.1,ih.2]
      simp only [Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      omega

theorem transportedEvaluation (p : Row) (a b : Value) (path : List Bool)
    (A : accept p a b path=true) (u v : Int) (U : 0≤u) (V : 0≤v) (S : 0<u+v) :
    let t := lift path u v
    let x := affine a b t.1 t.2 (by rw [(BernsteinDyadicEndpoint2130.mass path u v U V).2.2]; exact Int.mul_pos (Int.pow_pos (by decide)) S)
    (read p x).d ≤ (widthStock (compact p) a b*((2:Int)^path.length)^(degree p))*(read p x).v := by
  dsimp only
  let d := degree p
  let c := controls p a b
  let s := widthStock (compact p) a b
  have T : 0<(lift path u v).1+(lift path u v).2 := by
    rw [(BernsteinDyadicEndpoint2130.mass path u v U V).2.2]
    exact Int.mul_pos (Int.pow_pos (by decide)) S
  have M := (BernsteinExactPrunedGate2140.exact _ _ _ _).mp A
  have E : ∀ i, i≤d → 1≤descend d c path i :=
    (BernsteinLeafMinimum.rowMin_iff _ _).mp M
  have F := BernsteinGeneric2035.monotone (c:=fun _ => 1) U V d E
  rw [BernsteinGeneric2035.constant,Int.one_mul,BernsteinDyadicEndpoint2130.transport] at F
  rw [←Int.one_mul (read p (affine a b (lift path u v).1 (lift path u v).2 T)).d]
  apply (same_margin (BernsteinRawUniform2135.affine_alias p a b _ _ T) 1
    (s*((2:Int)^path.length)^d)).mp
  change 1*(s*((lift path u v).1+(lift path u v).2)^d) ≤
    (s*((2:Int)^path.length)^d)*eval c (lift path u v).1 (lift path u v).2 d
  rw [Int.one_mul,(BernsteinDyadicEndpoint2130.mass path u v U V).2.2,
    BernsteinMarginCompleteness2130.mul_pow,←Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left F (Int.le_of_lt (Int.mul_pos
    (WindowBernsteinAlias.positive (CompactEagerFTC.positive p) a b) (Int.pow_pos (Int.pow_pos (by decide)))))

#print axioms transportedEvaluation
#print axioms liftLinear
#print axioms paired
#print axioms computed
#print axioms positiveAt
end CoefficientPole.BernsteinPathMargin2310
