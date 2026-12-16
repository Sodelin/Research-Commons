import SpotMeshAnchor0250
import MonotoneMeshImage0305
import FiniteSecantProduct
set_option autoImplicit false
namespace CoefficientPole.NonlinearTaggedPush0305
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open WindowOscillation (InWindow)
open RelationalTail (Sep)
open MovingWindow (Near)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)
open GaugeReplay (carryArea carryLe carryAdd carrySep)
open CubicTiltFTC (prod)
open OrdinaryTag (Sum positive_span)
open OptionalTailBudget (AbsAtMost)
local notation "M" => RealLinear.mul

def pull (P D : Value → Value) (G : Value → Value → Prop) (t w : Value) : Prop :=
  ∃ z, G (P t) z ∧ Same w (M z (D t))

def StrictOn (P : Value → Value) (a b : Value) : Prop :=
  ∀ x y, InWindow x a b → InWindow y a b → lt x y → lt (P x) (P y)

def Exact (P : Value → Value) (S : Value → Value → Value) : Prop :=
  ∀ x y, Same (area x y (S x y)) (add (P y) (neg (P x)))

private theorem sameOrder (P : Value → Value) (R : ∀ {x y}, Same x y → Same (P x) (P y))
    {a b x y : Value} (S : StrictOn P a b) (X : InWindow x a b) (Y : InWindow y a b) (H : le x y) :
    le (P x) (P y) := by
  by_cases T : lt x y
  · exact Int.le_of_lt (S x y X Y T)
  · have E : Same x y := Int.le_antisymm H (Int.le_of_not_gt T)
    exact carryLe rfl (R E) (Int.le_refl _)

private theorem nearAbs {e : Int} (E : 0<e) {u v : Value} (B : Near e u v) :
    AbsAtMost (unit E) (add u (neg v)) := by
  obtain ⟨F,G⟩ := B
  have L := Int.le_of_lt (Int.lt_of_not_ge G)
  have R := Int.le_of_lt (Int.lt_of_not_ge F)
  change e*(u.v*v.d-v.v*u.d)≤v.d*u.d at L
  change e*(v.v*u.d-u.v*v.d)≤u.d*v.d at R
  constructor
  · change (u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul]
    simpa only [Int.mul_comm] using L
  · change -(u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [show -v.v*u.d= -(v.v*u.d) from Int.neg_mul ..,←Int.sub_eq_add_neg,Int.neg_sub,Int.one_mul]
    simpa only [Int.mul_comm] using R

private theorem scaleLe {y z u v : Value} (YZ : le y z) (UV : le u v) :
    le (area y z u) (area y z v) := by
  let d := AdjacentSplice.delta z y
  have W : 0≤d := Int.sub_nonneg_of_le YZ
  have P := Int.mul_le_mul_of_nonneg_left UV
    (Int.mul_nonneg W (Int.le_of_lt (Int.mul_pos z.pos y.pos)))
  change d*u.v*((z.d*y.d)*v.d)≤d*v.v*((z.d*y.d)*u.d)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using P

private theorem absRecode {u v z w : Value} (E : Same u v) (R : Same z w)
    (A : AbsAtMost z u) : AbsAtMost w v :=
  ⟨carryLe E R A.1,carryLe (WindowPacket.neg_same E) R A.2⟩

private theorem areaNeg (y z v : Value) : Same (area y z (neg v)) (neg (area y z v)) := by
  simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]

private theorem cellAbs {y z u v : Value} {e : Int} (YZ : le y z) (E : 0<e)
    (H : Near e u v) :
    AbsAtMost (area y z (unit E)) (add (area y z u) (neg (area y z v))) := by
  let w := add u (neg v)
  have P := nearAbs E H
  exact absRecode (same_trans (GaugeLedger.linear y z u (neg v)) (carryAdd rfl (areaNeg ..))) rfl
    ⟨scaleLe YZ P.1,carryLe (areaNeg ..) rfl (scaleLe YZ P.2)⟩

private theorem subScale (a b z : Value) :
    Same (add (M a z) (neg (M b z))) (M (add a (neg b)) z) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,neg,Int.mul_neg,Int.neg_mul,
    Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem areaExact {P : Value → Value} {S : Value → Value → Value} (E : Exact P S) (u v z : Value) :
    Same (area u v (M z (S u v))) (area (P u) (P v) z) := by
  have A := FiniteSecantProduct.scale (E u v) z
  have B : Same (add (P v) (neg (P u))) (SymbolicResidual0015.disp (P u) (P v)) := rfl
  rw [TernarySecantControl0215.areaEq (P u) (P v)]
  refine same_trans ?_ (same_trans A (same_trans (subScale ..) (prod B rfl)))
  simp only [Same,area,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

/-- Transport the *actual* finite subdivision and tags through a
    strictly monotone map. The Jacobian tag replaces the cell secant,
    and its error accumulates with total source width, not cell count. -/
theorem push {P D : Value → Value} {S : Value → Value → Value} {G : Value → Value → Prop}
    {a b u v w : Value} {i j e : Int} (I : 0<i) (E : 0<e)
    (Mono : StrictOn P a b) (R : ∀ {x y}, Same x y → Same (P x) (P y)) (C : Exact P S)
    (F : ∀ x y, InWindow x a b → InWindow y a b → Near i x y → Near j (P x) (P y))
    (B : ∀ x y t z, InWindow x a b → InWindow y a b → le x t → le t y →
      Near i x y → G (P t) z → Near e (M z (D t)) (M z (S x y)))
    (U : le a u) (V : le v b) (T : Sum (pull P D G) i u v w) :
    ∃ z, Sum G j (P u) (P v) z ∧ AbsAtMost (area u v (unit E)) (add w (neg z)) := by
  induction T with
  | @leaf y z t w YZ Fine YT TZ Gt =>
    obtain ⟨d,Hd,W⟩ := Gt
    have L := Int.le_of_lt YZ
    have WY : InWindow y a b := ⟨U,Spike.Stack.transV L V⟩
    have WZ : InWindow z a b := ⟨Spike.Stack.transV U L,V⟩
    have WT : InWindow t a b := ⟨Spike.Stack.transV U YT,Spike.Stack.transV TZ V⟩
    have Z : Near i y z := ⟨Fine,fun K => Int.not_le_of_gt (RelationalTail.pos I K) L⟩
    have A := cellAbs L E (B y z t d WY WZ YT TZ Z Hd)
    have D' := areaExact C y z d
    refine ⟨area (P y) (P z) d,.leaf (Mono y z WY WZ YZ) (F y z WY WZ Z).1
      (sameOrder P R Mono WY WT YT) (sameOrder P R Mono WT WZ TZ) Hd,?_⟩
    exact absRecode (carryAdd (carryArea rfl rfl W.symm) (WindowPacket.neg_same D')) rfl A
  | @join y t z u v L R IL IR =>
    obtain ⟨p,Pp,A⟩ := IL U (Spike.Stack.transV (Int.le_of_lt (positive_span R)) V)
    obtain ⟨q,Q,B⟩ := IR (Spike.Stack.transV U (Int.le_of_lt (positive_span L))) V
    have C : Same (add (add u (neg p)) (add v (neg q))) (add (add u v) (neg (add p q))) := by
      simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
        Int.neg_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega
    exact ⟨add p q,.join Pp Q,absRecode C (GaugeLedger.telescope y t z (unit E)) (OptionalTailBudget.abs_add A B)⟩

#print axioms areaExact
#print axioms push
/-- Controlled monotone (not necessarily strict) nonlinear pushforward
    for mixed meshes. Output area uses the true mapped widths; only
    replacing the source Jacobian tag with the cell secant incurs error. -/
theorem pushBlock {P D : Value → Value} {S : Value → Value → Value} {G : Value → Value → Prop}
    {a b u v w : Value} {i j e : Int} (I : 0<i) (J : 0<j) (E : 0<e)
    (Mono : MonotoneMeshImage0305.Monotone P a b) (C : Exact P S)
    (F : MonotoneMeshImage0305.FineMap P a b i j)
    (B : ∀ x y t z, InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → G (P t) z → Near e (M z (D t)) (M z (S x y)))
    (U : InWindow u a b) (V : InWindow v a b) (T : FreeSeam.Block (pull P D G) a b i u v w) :
    ∃ z, FreeSeam.Block G (P a) (P b) j (P u) (P v) z ∧
      AbsAtMost (area u v (unit E)) (add w (neg z)) := by
  obtain ⟨g,T⟩ := T
  induction T with
  | @leaf y z w YZ Fine GT =>
    obtain ⟨t,AT,TB,⟨d,Hd,W⟩,Loc⟩ := GT
    have WT : InWindow t a b := ⟨AT,TB⟩
    have YT := Loc y (SignedOrderCore.refl _) YZ
    have ZT := Loc z YZ (SignedOrderCore.refl _)
    have Z : Near i y z := ⟨Fine,fun K => Int.not_le_of_gt (RelationalTail.pos I K) YZ⟩
    have A := cellAbs YZ E (B y z t d U V WT YT ZT Hd)
    have D' := areaExact C y z d
    refine ⟨area (P y) (P z) d,⟨StepMesh.Grid.leaf (Mono y z U V YZ) (F y z U V Z).1,
      MixedMesh.Read.leaf (MonotoneMeshImage0305.imageSpot (G:=pull P D G) J Mono F U V WT YT ZT Hd)⟩,?_⟩
    exact absRecode (carryAdd (carryArea rfl rfl W.symm) (WindowPacket.neg_same D')) rfl A
  | @join y t z u v g h _ _ IL IR =>
    have WT : InWindow t a b := ⟨Spike.Stack.transV U.1 (StepMesh.ordered g),
      Spike.Stack.transV (StepMesh.ordered h) V.2⟩
    obtain ⟨p,Pp,A⟩ := IL U WT
    obtain ⟨q,Q,B⟩ := IR WT V
    have C : Same (add (add u (neg p)) (add v (neg q))) (add (add u v) (neg (add p q))) := by
      simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
        Int.neg_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega
    exact ⟨add p q,FreeSeam.join Pp Q,absRecode C (GaugeLedger.telescope y t z (unit E)) (OptionalTailBudget.abs_add A B)⟩

#print axioms pushBlock
end CoefficientPole.NonlinearTaggedPush0305
