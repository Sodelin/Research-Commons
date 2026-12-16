import ProductSecant0430
import CompletedLogProductTransfer0405
set_option autoImplicit false
namespace CoefficientPole.ProductRule0430
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff)
open CalibrationCharacterization (Ready)
open MetricChart (Close)
open MovingWindow (Near atom)
open FiniteIntervalBounds (Bounded)
open AnchoredMean (Up)
open ProductSecant0430 (rightSide)
open SignedOrderCore (weak)
local notation "P" => RealLinear.product
local notation "R" => SignedQuotient.rate

private theorem eventuallyBounded {F : Family} (RF : Ready F) :
    ∃ M : Int, 0<M ∧ ∃ i : Nat, ∀ x, Late F i x → Bounded M x := by
  obtain ⟨M,i,I⟩ := EscapingNoCompletion2335.cauchyBound RF.1 RF.2
  obtain ⟨x,X⟩ := RF.1 i
  have N : 0≤M := by
    apply Int.le_of_mul_le_mul_right _ x.pos
    rw [Int.zero_mul]
    exact Int.le_trans (Int.ofNat_zero_le x.v.natAbs) (I x X)
  refine ⟨M+1,by omega,i,fun x X => ?_⟩
  have H := I x X
  have L : x.v ≤ SquarefreeGuardTransfer.mag x.v := Int.le_natAbs
  have U : -x.v ≤ SquarefreeGuardTransfer.mag x.v := by
    simpa only [SquarefreeGuardTransfer.mag,Int.natAbs_neg] using (Int.le_natAbs (a:=-x.v))
  have Q := Int.mul_le_mul_of_nonneg_right (show M≤M+1 by omega) (weak x.pos)
  constructor
  · change (-(M+1))*x.d≤x.v*1
    rw [Int.neg_mul,Int.mul_one]
    omega
  · change x.v*1≤(M+1)*x.d
    rw [Int.mul_one]
    omega

private theorem enlarge {x y : Value} {M : Int} (B : Bounded M y) (H : Near 1 x y) :
    Bounded (M+1) x := by
  obtain ⟨L,U⟩ := B
  change (-M)*y.d≤y.v*1 at L
  change y.v*1≤M*y.d at U
  rw [Int.mul_one] at L U
  have A := Int.lt_of_not_ge H.1
  have C := Int.lt_of_not_ge H.2
  change 1*(y.v*x.d-x.v*y.d)<x.d*y.d at A
  change 1*(x.v*y.d-y.v*x.d)<y.d*x.d at C
  simp only [Int.one_mul,Int.mul_comm y.d x.d] at A C
  have E := Int.mul_le_mul_of_nonneg_right L (weak x.pos)
  have F := Int.mul_le_mul_of_nonneg_right U (weak x.pos)
  have EN : -(M*(x.d*y.d))≤y.v*x.d := by
    rw [←Int.neg_mul,Int.mul_comm x.d y.d,←Int.mul_assoc]
    exact E
  have FN : y.v*x.d≤M*(x.d*y.d) := by
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using F
  constructor
  · change (-(M+1))*x.d ≤ x.v*1
    rw [Int.mul_one]
    apply Int.le_of_mul_le_mul_right _ y.pos
    rw [Int.mul_assoc,Int.neg_mul,Int.add_mul,Int.one_mul,Int.neg_add]
    omega
  · change x.v*1 ≤ (M+1)*x.d
    rw [Int.mul_one]
    apply Int.le_of_mul_le_mul_right _ y.pos
    simp only [Int.add_mul,Int.one_mul,Int.mul_assoc]
    omega

/-- Quantitative local continuity of multiplication; the threshold depends
    only on the two limiting names, never on the moving secant rates. -/
theorem productClose {A B : Family} (RA : Ready A) (RB : Ready B) {j : Int} (J : 0<j) :
    ∃ k : Int, 0<k ∧ ∀ F G : Family, Close k F A → Close k G B →
      Close j (P F G) (P A B) := by
  obtain ⟨M,MP,i,I⟩ := eventuallyBounded RA
  obtain ⟨N,NP,l,L⟩ := eventuallyBounded RB
  let a := (2*j)*(N+1)
  let b := (2*j)*M
  have P0 : 0<2*j := Int.mul_pos (by decide) J
  have AP : 0<a := Int.mul_pos P0 (Int.add_pos NP (by decide))
  have BP : 0<b := Int.mul_pos P0 MP
  let k := 1+(a+b)
  have KP : 0<k := by dsimp [k]; omega
  have ka : a≤k := by dsimp [k]; omega
  have kb : b≤k := by dsimp [k]; omega
  have k0 : 1≤k := by dsimp [k]; omega
  refine ⟨k,KP,fun F G X Y => ?_⟩
  obtain ⟨d,D⟩ := NamedContinuity.clip AP ka X
  obtain ⟨e,E⟩ := NamedContinuity.clip BP kb Y
  obtain ⟨h,H⟩ := NamedContinuity.clip (by decide : (0:Int)<1) k0 Y
  let t := max (max d e) (max h (max i l))
  have td : d≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have te : e≤t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have th : h≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have ti : i≤t := Nat.le_trans (Nat.le_max_left ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have tl : l≤t := Nat.le_trans (Nat.le_max_right ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  refine ⟨t,?_⟩
  rintro _ _ ⟨s,S,f,g,HF,HG,rfl⟩ ⟨z,Z,u,v,UA,VB,rfl⟩
  exact FiniteProductModulus.bounded_product_near J
    (I u (lower_cutoff (Nat.le_trans ti Z) UA))
    (enlarge (L v (lower_cutoff (Nat.le_trans tl Z) VB))
      (H g v (lower_cutoff (Nat.le_trans th S) HG) (lower_cutoff (Nat.le_trans th Z) VB)))
    (D f u (lower_cutoff (Nat.le_trans td S) HF) (lower_cutoff (Nat.le_trans td Z) UA))
    (E g v (lower_cutoff (Nat.le_trans te S) HG) (lower_cutoff (Nat.le_trans te Z) VB))

/-- Relative punctual limit on a stated domain, with actual signed secants.
    Readiness and apartness are separate from the approximation statement. -/
def Local (dom : Family → Prop) (X : Family) (F G : Family → Family) : Prop :=
  ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, dom Y → Close m X Y → Close j (F Y) (G Y)

theorem limit {dom : Family → Prop} {X A C DF DG : Family} {B D : Family → Family}
    (RX : Ready X) (RA : Ready A) (RC : Ready C) (RF : Ready DF) (RG : Ready DG)
    (RDom : ∀ Y, dom Y → Ready Y ∧ Ready (B Y) ∧ Ready (D Y) ∧ (Up X Y ∨ Up Y X))
    (FD : Local dom X (fun Y => R X A Y (B Y)) (fun _ => DF))
    (GD : Local dom X (fun Y => R X C Y (D Y)) (fun _ => DG))
    (GV : Local dom X D (fun _ => C)) :
    Local dom X (fun Y => R X (P A C) Y (P (B Y) (D Y)))
      (fun _ => PiecewiseMesh.pair (P DF C) (P A DG)) := by
  intro j J
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
  obtain ⟨a,AP,L⟩ := productClose RF RC J4
  obtain ⟨b,BP,Rt⟩ := productClose RA RG J4
  obtain ⟨f,FP,F⟩ := FD a AP
  obtain ⟨g,GP,G⟩ := GD b BP
  obtain ⟨v,VP,V⟩ := GV a AP
  let m := max f (max g v)
  refine ⟨m,Int.lt_of_lt_of_le FP (Int.le_max_left ..),fun Y DY MY => ?_⟩
  obtain ⟨RY,RB,RD,XY⟩ := RDom Y DY
  have S₁ := ProductSecant0430.readyRate RX RA RY RB XY
  have S₂ := ProductSecant0430.readyRate RX RC RY RD XY
  have SP := PiecewiseMesh.supply.mpr
    ⟨RealLinear.supply (RealLinear.center _ _) S₁.1 RD.1,RealLinear.supply (RealLinear.center _ _) RA.1 S₂.1⟩
  have L0 := L _ _ (F Y DY (NamedContinuity.clip FP (Int.le_max_left ..) MY))
    (V Y DY (NamedContinuity.clip VP (Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)) MY))
  have R0 := Rt _ _ (NamedContinuity.close_of_agree ⟨RA.2,RA.2⟩ BP)
    (G Y DY (NamedContinuity.clip GP (Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)) MY))
  have W := CompletedLogProductTransfer0405.pairClose L0 R0
  exact NamedContinuity.join SP
    (NamedContinuity.close_of_agree (ProductSecant0430.agrees RX RY RA RB RC RD XY) J2) W

#print axioms productClose
#print axioms limit
end CoefficientPole.ProductRule0430

