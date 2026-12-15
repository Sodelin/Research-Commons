import PowerTagError
import IntegralOrdinateBound1610
import CofinalMeshBudget1705
set_option autoImplicit false
namespace PowerIntegral
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same Sat same_trans delta)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open Spike.Stack (both transV symV negative)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel flip)
open FinitePowerSecant (secant derivative)
open UnitPowerModulus (power)
open OptionalTailBudget (AbsAtMost)
open FiniteIntervalBounds (Bounded)
open RelationalTail (Sep)
open CubicCellBudget (width area_width)
open SquarePreimageAdmission (Admits)
open LengthWeightedGrid (inverse_rank)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
variable {x y t u v a b : Value} {B : Int} {G : Graph}

def coefficient (n : Nat) : Int := Int.ofNat (n+2)*Int.ofNat (n+1)
private theorem coefficient_pos (n : Nat) : 0<coefficient n := mulPos (positive (n+1)) (positive n)
private theorem wpos (h : lt x y) : 0<(width x y).v := by
  dsimp only [width,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [RationalProgram.nt,←Int.sub_eq_add_neg]
  exact (gap _ _).mp h

private theorem massoc (x y z : Value) : mul (mul x y) z=mul x (mul y z) := by
  dsimp only [mul]; congr 1 <;> exact slide _ _ _

theorem averaged (n : Nat) (x y u : Value) :
    Same (area (power (n+2) x) (power (n+2) y) u) (area x y (mul (secant (n+1) x y) u)) := by
  have a := same_trans (area_width x y (secant (n+1) x y)).symm (FinitePowerSecant.exact_increment (n+1) x y)
  have b := CubicTiltFTC.prod a (show Same u u from rfl)
  rw [massoc] at b
  have c := QuadraticTiltFTC.dist (power (n+2) y) (power (n+2) x) u
  refine same_trans (RealLinear.slope _ _ _) (same_trans c.symm ?_)
  exact same_trans b.symm (area_width _ _ _).symm

theorem balance (n : Nat) (x y t u : Value) :
    Same (add (area x y (mul (derivative (n+1) t) u))
      (area x y (mul (add (secant (n+1) x y) (neg (derivative (n+1) t))) u))) (area (power (n+2) x) (power (n+2) y) u) := by
  let S := mul (derivative (n+1) t) u
  let T := mul (secant (n+1) x y) u
  have H : Same (mul (add (secant (n+1) x y) (neg (derivative (n+1) t))) u) (add T (neg S)) :=
    QuadraticTiltFTC.dist (secant (n+1) x y) (derivative (n+1) t) u
  have A := GaugeReplay.carryAdd (show Same S S from rfl) H
  rw [←Spike.Stack.assoc] at A
  exact same_trans (GaugeLedger.linear _ _ _ _).symm
    (same_trans (GaugeReplay.carryArea rfl rfl (same_trans A (cancel S T)))
    (averaged n _ _ _).symm)

theorem signed_cell (n : Nat) (hB : 0≤B) (hu : Bounded B u) (ax : le (atom 0) x)
    (yb : le y (atom 1)) (xy : lt x y) (xt : le x t) (ty : le t y) :
    AbsAtMost (area x y (mul (width x y) (atom (coefficient n*B))))
      (area x y (mul (add (secant (n+1) x y) (neg (derivative (n+1) t))) u)) := by
  have p := PowerTagError.actual n ax yb xy xt ty
  have wp : 0<(mul (width x y) (atom (coefficient n))).v := mulPos (wpos xy) (coefficient_pos n)
  obtain ⟨l,r⟩ := SquareBoundedSubstitution.abs_mul_int hB (weak wp) p hu
  rw [massoc] at l r
  change le _ (mul (width x y) (atom (coefficient n*B))) at l r
  have sign : Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign neg := .inr rfl
  exact ⟨Spike.Stack.Twin.Secant.Strip.increase xy l,
    (Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign.weight sign _ _ _).symm ▸
      Spike.Stack.Twin.Secant.Strip.increase xy r⟩

def Enclosed (a b : Value) := le (atom 0) a ∧ lt a b ∧ le b (atom 1)

def pull (n : Nat) (G : Graph) : Graph :=
  fun t v=>∃ z u, G z u ∧ Same (power (n+2) t) z ∧ Same v (mul (derivative (n+1) t) u)

def PreimageDense (n : Nat) (G : Graph) (a b : Value) :=
  ∀ t l r,le a t → le t b → lt l t → lt t r →
    ∃ x,le a x ∧ le x b ∧ lt l x ∧ lt x r ∧ Admits G (power (n+2) x)

theorem density {n : Nat} : Dense (pull n G) a b ↔ PreimageDense n G a b := by
  constructor
  · intro h t l r x y p q
    obtain ⟨z,v,a,b,c,d,u,w,g,e,_⟩ := h t l r x y p q
    exact ⟨z,a,b,c,d,u,w,g,e⟩
  · intro h t l r x y p q
    obtain ⟨z,a,b,c,d,u,w,g,e⟩ := h t l r x y p q
    exact ⟨z,_,a,b,c,d,u,w,g,e,rfl⟩

def Amplitude (G : Graph) (B : Int) :=
  ∀ z v,le (atom 0) z → le z (atom 1) → G z v → Bounded B v

theorem saturation (h : Amplitude G B) : Amplitude (Sat G) B := by
  rintro z v a b ⟨q,w,p,e,f⟩
  obtain ⟨l,u⟩ := h q w (GaugeReplay.carryLe rfl e.symm a) (GaugeReplay.carryLe e.symm rfl b) p
  exact ⟨GaugeReplay.carryLe rfl f l,GaugeReplay.carryLe f rfl u⟩

theorem cell_local (n : Nat) (p : Enclosed a b) (hB : 0≤B) (h : Amplitude G B)
    (m : Int) (hm : 0<m) :
    MonotoneMeshBudget.Local (power (n+2)) (pull n G) G a b (SquareWidthRank.rank (coefficient n*B) m) (inverse_rank m hm) := by
  rintro x y t v ax yb xy fine xt ty ⟨z,u,g,e,s⟩
  have tag : Sat G (power (n+2) t) u := ⟨z,u,g,e.symm,rfl⟩
  have x1 := transV p.1 ax
  have y2 := transV yb p.2.2
  have a1 := transV x1 xt
  have a2 := transV ty y2
  have lo := UnitPowerModulus.weakly (n+1) (show le (atom 0) (atom 0) from refl _) a1
  have hi := UnitPowerModulus.weakly (n+1) a1 a2
  rw [RepresentedUnitPower.zero] at lo
  rw [RepresentedUnitPower.one] at hi
  obtain ⟨l,r⟩ := signed_cell n hB (saturation h _ _ lo hi tag) x1 y2 xy xt ty
  let S := area x y v
  let T := area (power (n+2) x) (power (n+2) y) u
  let E := area x y (mul (add (secant (n+1) x y) (neg (derivative (n+1) t))) u)
  let A := area x y (inverse_rank m hm)
  have c : Same (add S E) T :=
    same_trans (GaugeReplay.carryAdd (GaugeReplay.carryArea rfl rfl s) rfl)
      (balance n x y t u)
  have b := Spike.Stack.Twin.Secant.Strip.increase xy (SquareWidthRank.budget hm xy fine)
  have cb : le E A := transV l b
  have db : le (neg E) A := transV r b
  have H : Same (add (add S E) (neg E)) S := by
    rw [symV S E]
    exact cancel E S
  exact ⟨u,tag,GaugeReplay.carryLe H (GaugeReplay.carryAdd c rfl) (Spike.Stack.monotone (add S E) db),
    GaugeReplay.carryLe c rfl (Spike.Stack.monotone S cb)⟩

theorem cofinal (n : Nat) (p : Enclosed a b) (hB : 0≤B) (h : Amplitude G B) :
    MonotoneMeshBudget.Cofinal (power (n+2)) (pull n G) G a b := by
  intro m hm
  have z : 0≤coefficient n*B := by
    have t := scale (coefficient_pos n) hB
    rwa [timesComm (coefficient n) 0,zeroTimes] at t
  exact ⟨_,SquareWidthRank.rank_pos z hm,cell_local n p hB h m hm⟩

theorem recover (n : Nat) (p : Enclosed a b) (g : Integrates G (atom 0) (atom 1))
    (d : PreimageDense n G a b) :
    Integrates (pull n G) a b ∧ Agree (ordinary (pull n G) a b) (ordinary G (power (n+2) a) (power (n+2) b)) := by
  obtain ⟨B,hB,h⟩ := IntegralOrdinateBound.bounded g
  have l := UnitPowerModulus.weakly (n+1) (show le (atom 0) (atom 0) from refl _) p.1
  have r := UnitPowerModulus.weakly (n+1) (transV p.1 (weak p.2.1)) p.2.2
  rw [RepresentedUnitPower.zero] at l
  rw [RepresentedUnitPower.one] at r
  have i := (IntrinsicNamedAddition.restrict g l (UnitPowerModulus.increasing (n+1) p.1 p.2.1) r).1
  have C := UnitPowerModulus.chart (n+1)
  have geo : CofinalMeshBudget.Geometry (power (n+2)) a b :=
    ⟨⟨fun x y ax xy yb=>C.weak_order x y (transV p.1 ax) xy (transV yb p.2.2),
      fun x y ax xy yb=>C.strict_order x y (transV p.1 ax) xy (transV yb p.2.2)⟩,
      fun j hj=>by
        obtain ⟨k,hk,K⟩ := C.forward_modulus j hj
        exact ⟨k,hk,fun x y ax xy yb=>K x y (transV p.1 ax) xy (transV yb p.2.2)⟩⟩
  exact CofinalMeshBudget.recover geo (cofinal n p hB h) p.2.1
    (OrdinaryTag.supply.mpr ⟨p.2.1,density.mpr d⟩) i

theorem local_iff (n : Nat) (p : Enclosed a b) (g : Integrates G (atom 0) (atom 1)) :
    PreimageDense n G a b ↔
      Integrates (pull n G) a b ∧ Agree (ordinary (pull n G) a b) (ordinary G (power (n+2) a) (power (n+2) b)) :=
  ⟨recover n p g,fun h=>density.mp (OrdinaryTag.supply.mp h.1.1).2⟩

#print axioms signed_cell
#print axioms cell_local
#print axioms recover
#print axioms local_iff
end PowerIntegral
