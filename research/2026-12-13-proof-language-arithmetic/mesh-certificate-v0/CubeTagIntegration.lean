import CubicCellBudget
import IntegralOrdinateBound1610
set_option autoImplicit false
namespace CubeTagIntegration
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le area)
open CutAudit (lt)
open AdjacentSplice (Sat Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open RelationalTail (Sep)
open MovingWindow (atom)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV symV)
open CubicTiltFTC (cube sec)
open CubicCellBudget (width weight)
open LocalSquareSubstitution (Enclosed)
open SquarePreimageAdmission (Admits)
open LengthWeightedGrid (inverse_rank)
open FiniteIntervalBounds (Bounded)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)
variable {G : Graph} {a b : Value} {B : Int}

def pull (G : Graph) : Graph :=
  fun t v=>∃ z u, G z u ∧ Same (cube t) z ∧ Same v (mul (weight t) u)

def PreimageDense (G : Graph) (a b : Value) :=
  ∀ t l r,le a t → le t b → lt l t → lt t r →
    ∃ x,le a x ∧ le x b ∧ lt l x ∧ lt x r ∧ Admits G (cube x)

theorem density : Dense (pull G) a b ↔ PreimageDense G a b := by
  constructor
  · intro h t l r x y p q
    obtain ⟨z,v,a,b,c,d,u,w,g,e,_⟩ := h t l r x y p q
    exact ⟨z,a,b,c,d,u,w,g,e⟩
  · intro h t l r x y p q
    obtain ⟨z,a,b,c,d,u,w,g,e⟩ := h t l r x y p q
    exact ⟨z,_,a,b,c,d,u,w,g,e,rfl⟩

def Amplitude (G : Graph) (B : Int) :=
  ∀ z v,le (atom 1) z → le z (atom 8) → G z v → Bounded B v

theorem saturation (h : Amplitude G B) : Amplitude (Sat G) B := by
  rintro z v a b ⟨q,w,p,e,f⟩
  obtain ⟨l,u⟩ := h q w (GaugeReplay.carryLe rfl e.symm a) (GaugeReplay.carryLe e.symm rfl b) p
  exact ⟨GaugeReplay.carryLe rfl f l,GaugeReplay.carryLe f rfl u⟩

theorem cell_local (p : Enclosed a b) (hB : 0≤B) (h : Amplitude G B)
    (m : Int) (hm : 0<m) :
    MonotoneMeshBudget.Local cube (pull G) G a b (SquareWidthRank.rank (12*B) m) (inverse_rank m hm) := by
  rintro x y t v ax yb xy fine xt ty ⟨z,u,g,e,s⟩
  have tag : Sat G (cube t) u := ⟨z,u,g,e.symm,rfl⟩
  have x1 := transV p.1 ax
  have y2 := transV yb p.2.2
  have a1 := transV x1 xt
  have a2 := transV ty y2
  have lo : le (atom 1) (cube t) := CubeWindowGeometry.positive_weak (refl _) a1
  have hi : le (cube t) (atom 8) := CubeWindowGeometry.positive_weak a1 a2
  obtain ⟨l,r⟩ := CubicCellBudget.signed_cell hB (saturation h _ _ lo hi tag) x1 y2 xy xt ty
  let S := area x y v
  let T := area (cube x) (cube y) u
  let E := area x y (mul (add (sec x y) (neg (weight t))) u)
  let A := area x y (inverse_rank m hm)
  have c : Same (add S E) T :=
    same_trans (GaugeReplay.carryAdd (GaugeReplay.carryArea rfl rfl s) rfl)
      (CubicCellBudget.balance x y t u)
  have b := Spike.Stack.Twin.Secant.Strip.increase xy (SquareWidthRank.budget hm xy fine)
  have cb : le E A := transV l b
  have db : le (neg E) A := transV r b
  have H : Same (add (add S E) (neg E)) S := by
    rw [symV S E]
    exact cancel E S
  exact ⟨u,tag,GaugeReplay.carryLe H (GaugeReplay.carryAdd c rfl) (Spike.Stack.monotone (add S E) db),
    GaugeReplay.carryLe c rfl (Spike.Stack.monotone S cb)⟩

theorem cofinal (p : Enclosed a b) (hB : 0≤B) (h : Amplitude G B) :
    MonotoneMeshBudget.Cofinal cube (pull G) G a b := by
  intro m hm
  have z : 0≤12*B := by
    have t := scale (show (0:Int)<12 from by decide) hB
    rwa [timesComm 12 0,zeroTimes] at t
  exact ⟨_,SquareWidthRank.rank_pos z hm,cell_local p hB h m hm⟩

theorem recover (p : Enclosed a b) (g : Integrates G (atom 1) (atom 8))
    (d : PreimageDense G a b) :
    Integrates (pull G) a b ∧ Agree (ordinary (pull G) a b) (ordinary G (cube a) (cube b)) := by
  obtain ⟨B,b,h⟩ := IntegralOrdinateBound.bounded g
  have a := CubeWindowGeometry.positive_weak (show le (atom 1) (atom 1) from refl _) p.1
  have c := CubeWindowGeometry.positive_weak (transV p.1 (weak p.2.1)) p.2.2
  have i := (IntrinsicNamedAddition.restrict g a (CubeWindowGeometry.positive_order p.1 p.2.1) c).1
  exact MonotoneMeshBudget.recover (MonotoneMeshBudget.cube p) (cofinal p b h) p.2.1
    (OrdinaryTag.supply.mpr ⟨p.2.1,density.mpr d⟩) i

theorem local_iff (p : Enclosed a b) (g : Integrates G (atom 1) (atom 8)) :
    PreimageDense G a b ↔
      Integrates (pull G) a b ∧ Agree (ordinary (pull G) a b) (ordinary G (cube a) (cube b)) :=
  ⟨recover p g,fun h=>density.mp (OrdinaryTag.supply.mp h.1.1).2⟩

#print axioms density
#print axioms cell_local
#print axioms cofinal
#print axioms recover
#print axioms local_iff
end CubeTagIntegration
