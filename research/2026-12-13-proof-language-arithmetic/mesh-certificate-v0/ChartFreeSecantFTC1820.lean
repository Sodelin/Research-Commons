import SecantControlIntegral1810
import WidthRemainderFTC
set_option autoImplicit false
namespace ChartFreeSecantFTC
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open RealLinear (mul)
open RelationalTail (Supply Sep)
open OrdinaryTag (ordinary Sum)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open LengthWeightedGrid (inverse_rank required required_pos)
open WidthRemainderFTC (LocalWidth Cells)
open CompletedPacket (increment)
open MixedMesh (stage)
variable {a b : Value} {P d : Value→Value} {S : Value→Value→Value} {M C : Int}

def derivative (d : Value→Value) : Graph := fun t v=>Same v (d t)

theorem dense (d : Value→Value) : Dense (derivative d) a b := by
  intro t r s A B L R
  exact ⟨t,d t,A,B,L,R,rfl⟩

private theorem mul_one (z : Value) : Same (mul z (atom 1)) z := by
  dsimp only [Same,mul,atom]
  rw [timesComm z.v 1,Int.one_mul,timesComm z.d 1,Int.one_mul]

private theorem boundary (x y : Value) : Same (area x y (atom 1)) (CubicCellBudget.width x y) :=
  same_trans (CubicCellBudget.area_width x y (atom 1)) (mul_one _)

theorem local_width (T : SecantProduct.Control P S d a b M C) :
    LocalWidth P (derivative d) a b := by
  intro m hm
  refine ⟨SquareWidthRank.rank C m,SquareWidthRank.rank_pos T.rate hm,?_⟩
  intro x y t v ax yb xy fine xt ty h
  have U : FiniteIntervalBounds.Bounded 1 (atom 1) := by
    exact ⟨show (-1:Int)≤1 from by decide,refl _⟩
  obtain ⟨l,r⟩ := SecantControlIntegral.signed_cell T (show (0:Int)≤1 from by decide)
    U ax yb xy xt ty
  rw [timesComm C 1,Int.one_mul] at l r
  let L := area x y v
  let Z := area x y (mul (add (S x y) (neg (d t))) (atom 1))
  let E := area x y (inverse_rank m hm)
  have K := SecantControlIntegral.balance T x y t (atom 1) ax yb xy
  have H : Same (add L Z) (increment P x y) := same_trans
    (GaugeReplay.carryAdd (GaugeReplay.carryArea rfl rfl (same_trans h (mul_one _).symm)) rfl)
    (same_trans K (boundary (P x) (P y)))
  have W := Spike.Stack.Twin.Secant.Strip.increase xy (SquareWidthRank.budget hm xy fine)
  have E₁ : le Z E := transV l W
  have E₂ : le (neg Z) E := transV r W
  have F : Same (add (add L Z) (neg Z)) L := by
    rw [Spike.Stack.symV L Z]
    exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel Z L
  exact ⟨GaugeReplay.carryLe F (GaugeReplay.carryAdd H rfl) (Spike.Stack.monotone (add L Z) E₂),
    GaugeReplay.carryLe H rfl (Spike.Stack.monotone L E₁)⟩

private theorem annotate {P : Value→Value} {G : Graph} {k j : Int} {V : Value}
    (hk : 0<k) (K : k≤j)
    (F : ∀ x y t w,le a x → le y b → lt x y → ¬Sep k x y → le x t → le t y → G t w →
      le (area x y w) (add (increment P x y) (area x y V)) ∧
      le (increment P x y) (add (area x y w) (area x y V)))
    {x y v : Value} (H : Sum G j x y v) (ax : le a x) (yb : le y b) :
    Cells P G j V x y v := by
  induction H with
  | leaf xy fine xt ty g =>
    have E := F _ _ _ _ ax yb xy
      (fun bad=>fine (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) K))) xt ty g
    exact .leaf xy fine xt ty g E.1 E.2
  | join p q I J =>
    exact .join (I ax (transV (weak (OrdinaryTag.positive_span q)) yb))
      (J (transV ax (weak (OrdinaryTag.positive_span p))) yb)

private theorem stage_le {i n : Nat} (p : i≤n) : stage i≤stage n := by
  have Q : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin Q (refl _)

theorem readout {P : Value→Value} {G : Graph} (ab : lt a b)
    (D : Dense G a b) (H : LocalWidth P G a b) :
    Integrates G a b ∧ Agree (ordinary G a b) (constant (increment P a b)) := by
  let L := ordinary G a b
  let T := constant (increment P a b)
  have S : Supply L := OrdinaryTag.supply.mpr ⟨ab,D⟩
  have U : Supply T := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  have CQ : RelationalTail.Cauchy T := by
    intro j hj
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ bad
    exact noLt (refl _) (RelationalTail.pos hj bad)
  have P : SquareTagIntegration.ApproxMatch L T := by
    intro n j hj
    let m := required a b j
    let hm := required_pos ab hj
    obtain ⟨k,hk,F⟩ := H m hm
    obtain ⟨i,e⟩ := oneRep hk
    change k=stage i at e
    refine ⟨i,?_⟩
    rintro v ⟨q,iq,V⟩
    have L := annotate hk (e.symm ▸ stage_le iq) F V (refl _) (refl _)
    have E := (WidthRemainderFTC.near_total hj L (LengthWeightedGrid.whole_small ab hj)).2
    exact ⟨_,⟨n,Nat.le_refl _,rfl⟩,E⟩
  have E := SquareTagIntegration.agree_match CQ P
  exact ⟨⟨S,CleanCut.cut S (NamedGraph.trans U E ⟨E.2,E.1⟩).1⟩,E⟩

theorem primitive (T : SecantProduct.Control P S d a b M C) (ab : lt a b) :
    Integrates (derivative d) a b ∧
    RationalCancellationTransfer.RationalExact (derivative d) a b (increment P) := by
  have H := local_width T
  have R := (readout ab (dense d) H).1
  exact ⟨R,WidthRemainderFTC.local_rational R H⟩

open CutHost (Point)
open RealWindow (Span readings)
open RationalCancellationTransfer (image)

theorem represented (T : SecantProduct.Control P S d a b M C) (ab : lt a b)
    {X Y : Point} (K : Span a b X Y) :
    Agree (readings (derivative d) a b X Y)
      (PrimitiveIncrement.difference (image P a b Y) (image P a b X)) :=
  WidthRemainderFTC.local_represented (primitive T ab).1 (local_width T) K

/-- The derivative observations may be sparse and independent. Only
    actual legal observations need to satisfy the secant certificate. -/
theorem local_width_on {G : Graph} (T : SecantProduct.Control P S d a b M C)
    (H : ∀ t v,G t v → Same v (d t)) : LocalWidth P G a b := by
  intro m hm
  obtain ⟨k,hk,F⟩ := local_width T m hm
  exact ⟨k,hk,fun x y t v ax yb xy fine xt ty U=>F x y t v ax yb xy fine xt ty (H _ _ U)⟩

theorem primitive_on {G : Graph} (T : SecantProduct.Control P S d a b M C) (ab : lt a b)
    (H : ∀ t v,G t v → Same v (d t)) (D : Dense G a b) :
    Integrates G a b ∧ RationalCancellationTransfer.RationalExact G a b (increment P) :=
  let W := local_width_on T H
  let I := (readout ab D W).1
  ⟨I,WidthRemainderFTC.local_rational I W⟩

theorem represented_on {G : Graph} (T : SecantProduct.Control P S d a b M C) (ab : lt a b)
    (H : ∀ t v,G t v → Same v (d t)) (D : Dense G a b) {X Y : Point}
    (K : Span a b X Y) :
    Agree (readings G a b X Y)
      (PrimitiveIncrement.difference (image P a b Y) (image P a b X)) :=
  WidthRemainderFTC.local_represented (primitive_on T ab H D).1 (local_width_on T H) K

#print axioms local_width
#print axioms readout
#print axioms primitive
#print axioms represented
#print axioms local_width_on
#print axioms primitive_on
#print axioms represented_on
end ChartFreeSecantFTC
