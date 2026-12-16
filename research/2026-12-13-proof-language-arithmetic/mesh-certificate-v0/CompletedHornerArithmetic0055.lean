import NamedRegularizedDerivative0045
set_option autoImplicit false
namespace CoefficientPole.CompletedHornerArithmetic0055
open ModulusZone (Value)
open MovingWindow (atom)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (constant)
open SignedOrderCore PairArithmetic
open SquarefreeGuardTransfer (mag)
local notation "M" => RealLinear.mul
private theorem tailBound {X : Family} (S : Supply X) (C : Cauchy X) :
    ∃ n : Int, 0<n ∧ ∃ i : Nat, ∀ v, Late X i v → FiniteIntervalBounds.Bounded n v := by
  obtain ⟨n,i,B⟩ := EscapingNoCompletion2335.cauchyBound S C
  obtain ⟨v,V⟩ := S i
  have N : 0≤n := by
    apply Int.le_of_mul_le_mul_right _ v.pos
    rw [Int.zero_mul]
    exact Int.le_trans (Int.ofNat_zero_le v.v.natAbs) (B v V)
  refine ⟨n+1,by omega,i,fun v V => ?_⟩
  apply RationalProgram.box.mpr
  have R := B v V
  have L : v.v ≤ mag v.v := Int.le_natAbs
  have G : -v.v ≤ mag v.v := by
    have H : -v.v ≤ mag (-v.v) := Int.le_natAbs
    unfold mag at H ⊢
    rwa [Int.natAbs_neg] at H
  have P : n*v.d ≤ (n+1)*v.d := Int.mul_le_mul_of_nonneg_right (by omega) (weak v.pos)
  exact ⟨by have H := Int.le_trans (Int.le_trans G R) P; omega,Int.le_trans (Int.le_trans L R) P⟩

theorem productCauchy {X Y : Family} (SX : Supply X) (SY : Supply Y) (CX : Cauchy X) (CY : Cauchy Y) :
    Cauchy (RealLinear.product X Y) := by
  obtain ⟨a,A,l,L⟩ := tailBound SX CX
  obtain ⟨b,B,r,R⟩ := tailBound SY CY
  intro j J
  have P := mulPos (positive 1) J
  obtain ⟨s,S⟩ := CX ((2*j)*b) (mulPos P B)
  obtain ⟨t,T⟩ := CY ((2*j)*a) (mulPos P A)
  let h := (l+r)+(s+t)
  have ll : l≤h := Nat.le_trans (Nat.le_add_right l r) (Nat.le_add_right ..)
  have rr : r≤h := Nat.le_trans (Nat.le_add_left r l) (Nat.le_add_right ..)
  have ss : s≤h := Nat.le_trans (Nat.le_add_right s t) (Nat.le_add_left ..)
  have tt : t≤h := Nat.le_trans (Nat.le_add_left t s) (Nat.le_add_left ..)
  refine ⟨h,?_⟩
  rintro _ _ ⟨n,N,x,y,U,V,rfl⟩ ⟨m,P,u,v,G,H,rfl⟩
  have down {F : Family} {k : Nat} {w : Value} {j : Nat} (K : k≤h) (Z : h≤j) (W : Late F j w) :=
    lower_cutoff (Nat.le_trans K Z) W
  exact (FiniteProductModulus.bounded_product_near J (L u (down ll P G)) (R y (down rr N V))
    ⟨S _ _ (down ss P G) (down ss N U),S _ _ (down ss N U) (down ss P G)⟩
    ⟨T _ _ (down tt P H) (down tt N V),T _ _ (down tt N V) (down tt P H)⟩).2

/-- Arithmetic on completed inputs uses independent late witnesses. -/
def sum (F G : Family) := JointTailTransfer.paired EndpointMotion.add F G

theorem sumCauchy {F G : Family} (CF : Cauchy F) (CG : Cauchy G) : Cauchy (sum F G) := by
  intro j J
  have J2 := mulPos (positive 1) J
  obtain ⟨i,I⟩ := CF (2*j) J2
  obtain ⟨k,K⟩ := CG (2*j) J2
  refine ⟨max i k,?_⟩
  intro u v U V
  obtain ⟨a,b,A,B,rfl⟩ := JointTailTransfer.unpack U
  obtain ⟨c,d,C,D,rfl⟩ := JointTailTransfer.unpack V
  have A' := lower_cutoff (Nat.le_max_left i k) A
  have C' := lower_cutoff (Nat.le_max_left i k) C
  have B' := lower_cutoff (Nat.le_max_right i k) B
  have D' := lower_cutoff (Nat.le_max_right i k) D
  exact CircleCompletion.joinNear (I a c A' C') (K b d B' D')

def horner (H : Family) : List Family → Family
  | [] => constant (atom 0)
  | C::Cs => sum (RealLinear.product H (horner H Cs)) C

theorem completed {H : Family} (S : Supply H) (C : Cauchy H) (cs : List Family)
    (R : ∀ f ∈ cs, Supply f ∧ Cauchy f) :
    Supply (horner H cs) ∧ Cauchy (horner H cs) := by
  induction cs with
  | nil =>
    have Z := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0)
      (x:=atom 0) ⟨refl _,refl _⟩
    exact ⟨Z.1,Z.2.1⟩
  | cons c cs IH =>
    obtain ⟨SC,CC⟩ := R c List.mem_cons_self
    obtain ⟨SS,CS⟩ := IH (fun f J => R f (List.mem_cons_of_mem _ J))
    exact ⟨JointTailTransfer.supply (RealLinear.supply (RealLinear.center _ _) S SS) SC,
      sumCauchy (productCauchy S SS C CS) CC⟩

inductive LateList (i : Nat) : List Family → List Value → Prop where
  | nil : LateList i [] []
  | cons {F : Family} {x : Value} {Fs : List Family} {xs : List Value} :
      Late F i x → LateList i Fs xs → LateList i (F::Fs) (x::xs)

/-- A common representation is only a witness for agreement. The
    polynomial's evaluation family still permits independent samples. -/
theorem witness {H : Family} {i : Nat} {h : Value} (L : Late H i h)
    (fs : List Family) (xs : List Value)
    (Holds : LateList i fs xs) :
    Late (horner H fs) i (FiniteHornerModulus.eval h xs) := by
  induction Holds with
  | nil => exact ⟨i,Nat.le_refl _,rfl⟩
  | @cons F x fs xs HX HFs IH =>
    exact ⟨i,Nat.le_refl _,_,_,(RealLinear.center _ _).pack _ _ _ L IH,HX,rfl⟩

#print axioms sumCauchy
#print axioms completed
#print axioms witness
end CoefficientPole.CompletedHornerArithmetic0055

namespace CoefficientPole.CompletedHornerArithmetic0055
open ModulusZone (Value)
open MovingWindow (atom)
open RelationalTail (Family Late Supply Cauchy)
open NamedGraph (constant)

def power (H : Family) : Nat → Family
  | 0 => constant (atom 1)
  | k+1 => RealLinear.product H (power H k)

theorem powerCompleted {H : Family} (HS : Supply H) (HC : Cauchy H) (k : Nat) :
    Supply (power H k) ∧ Cauchy (power H k) := by
  induction k with
  | zero =>
    have Z := BernsteinLocalMargin2140.rationalCenter (a:=atom 1) (b:=atom 1) (x:=atom 1)
      ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
    exact ⟨Z.1,Z.2.1⟩
  | succ k IH =>
    exact ⟨RealLinear.supply (RealLinear.center _ _) HS IH.1,productCauchy HS IH.1 HC IH.2⟩

theorem powerWitness {H : Family} {i : Nat} {h : Value} (L : Late H i h) (k : Nat) :
    Late (power H k) i (RationalShiftFactor0000.power h k) := by
  induction k with
  | zero => exact ⟨i,Nat.le_refl _,rfl⟩
  | succ k IH => exact (RealLinear.center _ _).pack _ _ _ L IH

#print axioms powerCompleted
#print axioms powerWitness
end CoefficientPole.CompletedHornerArithmetic0055
