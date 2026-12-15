import DiagonalGauge0935
set_option autoImplicit false
namespace GaugeJointConvergence0940
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryFreeSeam (Integrates)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Cauchy Late lower_cutoff)
open NamedWindowTransfer (restrict projected)
open JointTailTransfer (paired)
open SignedOrderCore PairArithmetic
open MixedMesh (stage)
open MovingWindow (Near)
open CutAudit (lt)
variable {G : Graph} {P : Value → Value} {a b : Value} {X Y : Point}
variable {F : Value → Value → Value}

private theorem stage_le {i r : Nat} (h : i≤r) : stage i≤stage r := by
  have q : Int.ofNat i ≤ Int.ofNat r := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin q (refl _)

/-- Ordinary integrability and rational exactness force convergence of the
    entire paired endpoint increment, without continuity or endpoint moduli. -/
theorem joint_cauchy (g : Integrates G a b) (s : Span a b X Y)
    (f : RationalCancellationTransfer.RationalExact G a b F) :
    Cauchy (paired F (restrict a b X) (restrict a b Y)) := by
  intro j hj
  have h2 := mulPos (positive 1) hj
  have h4 := mulPos (positive 1) h2
  obtain ⟨i,control⟩ := RationalCancellationTransfer.uniform_strict g f _ h4
  obtain ⟨m,hm⟩ := oneRep h4
  change 2*(2*j)=stage m at hm
  let r := i+m
  have d := (OrdinaryTag.supply.mp g.1).2
  obtain ⟨S,t⟩ := RealWindow.every d s r
  obtain ⟨v,z,tube⟩ := GridReadout.possible t (positive r)
  obtain ⟨k,sync⟩ := RealGrid.synchronize t (positive r) z
  obtain ⟨p,xp,py⟩ := s.2.1
  obtain ⟨l,cl⟩ := RealGrid.right xp
  obtain ⟨u,cu⟩ := RealGrid.left py
  let n := k+(l+u)
  have kn : k≤n := Nat.le_add_right k (l+u)
  have ln : l≤n := Nat.le_trans (Nat.le_add_right l u) (Nat.le_add_left (l+u) k)
  have un : u≤n := Nat.le_trans (Nat.le_add_left u l) (Nat.le_add_left (l+u) k)
  have together : ∀ w, Late (paired F (restrict a b X) (restrict a b Y)) n w → Near (2*j) v w := by
    intro w hw
    obtain ⟨x,y,hx,hy,rfl⟩ := JointTailTransfer.unpack hw
    have xg := projected hx
    have yg := projected hy
    have ax := (by obtain ⟨_,_,_,h⟩ := hx; exact h.1 : WindowSlope.le a x)
    have yb := (by obtain ⟨_,_,_,h⟩ := hy; exact h.2 : WindowSlope.le y b)
    have xy : lt x y := TubePatch.larger (weak (cl _ (lower_cutoff ln xg)))
      (cu _ (lower_cutoff un yg))
    obtain ⟨b',hb,block⟩ := sync x y (lower_cutoff kn xg)
      (lower_cutoff kn yg)
    have nearV := FiniteModulusSum.monotone h4 (hm ▸ stage_le (show m≤r from Nat.le_add_left m i))
      (tube b' hb)
    exact TubeAtlas.near_join nearV (control r (Nat.le_add_right i m) x y b' ax xy yb block)
  refine ⟨n,fun w q hw hq => ?_⟩
  have w' := together w hw
  exact (TubeAtlas.near_join ⟨w'.2,w'.1⟩ (together q hq)).2

theorem represented_delta (f : DiagonalGauge0935.CheckedDiagonal G P a b)
    (g : Integrates G a b) (s : Span a b X Y) :
    NamedGraph.Agree (readings G a b X Y)
      (paired (CompletedPacket.increment P) (restrict a b X) (restrict a b Y)) :=
  let h := DiagonalGauge0935.diagonal_exact f g
  RationalCancellationTransfer.represented g s h (joint_cauchy g s h)

/-- Both endpoint primitive laws are unnecessary for the increment readout;
    equality holds even without imposing either marginal value as a cut. -/
theorem represented_difference (f : DiagonalGauge0935.CheckedDiagonal G P a b)
    (g : Integrates G a b) (s : Span a b X Y) :
    NamedGraph.Agree (readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) := by
  have e := represented_delta f g s
  constructor
  · intro j hj
    obtain ⟨n,h⟩ := e.1 j hj
    exact ⟨n,fun x y hx hy=>h x y hx ((RationalCancellationTransfer.difference_late P).mpr hy)⟩
  · intro j hj
    obtain ⟨n,h⟩ := e.2 j hj
    exact ⟨n,fun x y hx hy=>h x y ((RationalCancellationTransfer.difference_late P).mpr hx) hy⟩

theorem represented_tests (f : DiagonalGauge0935.CheckedDiagonal G P a b)
    (g : Integrates G a b) (s : Span a b X Y) (p : Value) :
    let E := PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
      (RationalCancellationTransfer.image P a b X)
    (RelationalTail.Lower (readings G a b X Y) p ↔ RelationalTail.Lower E p) ∧
    (RelationalTail.Upper (readings G a b X Y) p ↔ RelationalTail.Upper E p) := by
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 s
  have mapSupply {T : Point} (sr : RelationalTail.Supply (restrict a b T)) :
      RelationalTail.Supply (RationalCancellationTransfer.image P a b T) := by
    intro n
    obtain ⟨x,i,ni,e⟩ := sr n
    exact ⟨P x,i,ni,x,e,rfl⟩
  exact FixedSorted.both (RealWindow.restriction g.1 g.2 s).1
    (PrimitiveIncrement.supply (mapSupply sy) (mapSupply sx)) (represented_difference f g s) p

#print axioms represented_tests
#print axioms represented_difference
#print axioms joint_cauchy
#print axioms represented_delta
end GaugeJointConvergence0940
