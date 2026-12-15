import CompletedReadoutModulus1800
set_option autoImplicit false
namespace ReadoutModulusConverse
open ModulusZone (Value)
open WindowSlope (le)
open CutHost (Point rat)
open RationalDensity (Graph Dense InDomain Thin values)
open UniformTagReplacement (CrossMod In)
open MetricChart (Close)
open MovingWindow (Near)
open NamedGraph (Agree constant)
open RelationalTail (Supply Cauchy)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open CompletedReadoutModulus (join constants reverse recode)
variable {a b : Value} {A B : Graph}

def BandMod (A B : Graph) (a b : Value) :=
  ∀ j : Int,0<j → ∃ k : Int,0<k ∧ ∀ X Y : Point,
    InDomain a b X.L X.U → InDomain a b Y.L Y.U →
    Close k (RealGrid.guess X) (RealGrid.guess Y) →
    Close j (values A a b X.L X.U) (values B a b Y.L Y.U)

private theorem lt_le {x y z : Value} (p : lt x y) (q : le y z) : lt x z := by
  have r := ltScale z.pos p
  have s := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at r s ⊢
  exact tri r s

private theorem le_lt {x y z : Value} (p : le x y) (q : lt y z) : lt x z := by
  have r := scale z.pos p
  have s := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at r s ⊢
  exact weakStrict r s

theorem inDomain {x : Value} (E : In a b x) : InDomain a b (rat x).L (rat x).U :=
  ⟨(rat x).core,fun _ H=>lt_le H E.1,fun _ H=>le_lt E.2 H⟩

private theorem const_supply (x : Value) : Supply (constant x) :=
  fun n=>⟨x,n,Nat.le_refl _,rfl⟩

private theorem at_rat (x : Value) {j : Int} (hj : 0<j) :
    Close j (RealGrid.guess (rat x)) (constant x) := by
  obtain ⟨n,C⟩ := (RealGrid.ready (rat x)).2 j hj
  refine ⟨n,?_⟩
  intro v t V T
  obtain ⟨_,_,h⟩ := T
  have X := RealGrid.fixed x n
  exact h.symm ▸ ⟨C x v X V,C v x V X⟩

private theorem near_constants {x y : Value} {j : Int} (N : Near j x y) :
    Close j (constant x) (constant y) := by
  refine ⟨0,?_⟩
  intro u v U V
  obtain ⟨_,_,hu⟩ := U
  obtain ⟨_,_,hv⟩ := V
  exact hu.symm ▸ hv.symm ▸ N

theorem near_rational_points {x y : Value} {j : Int} (hj : 0<j)
    (H : Near (2*(2*j)) x y) : Close j (RealGrid.guess (rat x)) (RealGrid.guess (rat y)) := by
  have j₂ := mulPos (positive 1) hj
  have j₄ := mulPos (positive 1) j₂
  exact join (const_supply y) (join (const_supply x) (at_rat x j₄) (near_constants H))
    (reverse (at_rat y j₂))

/-- Rational cross-precision can be recovered from continuous completed
    bands, provided they really recover actual legal rational ordinates.
    Only pointwise thinness is used to establish those readouts. -/
theorem restrict (ab : le a b) (DA : Dense A a b) (DB : Dense B a b)
    (AA : Thin A a b) (BB : Thin B a b) (H : BandMod A B a b) : CrossMod A B a b := by
  intro j hj
  have j₄ := mulPos (positive 1) (mulPos (positive 1) hj)
  obtain ⟨k,hk,T⟩ := H (2*(2*j)) j₄
  have k₄ := mulPos (positive 1) (mulPos (positive 1) hk)
  refine ⟨2*(2*k),k₄,?_⟩
  intro x y u v X Y U V N
  have W := T (rat x) (rat y) (inDomain X) (inDomain Y) (near_rational_points hk N)
  have α := RationalDensity.rational ab DA AA X.1 X.2 U
  have β := RationalDensity.rational ab DB BB Y.1 Y.2 V
  exact constants (recode hj α.1.1 β.1.1 ⟨α.2.2,α.2.1⟩ β.2 W)

theorem exact (ab : le a b) (DA : Dense A a b) (DB : Dense B a b)
    (AA : Thin A a b) (BB : Thin B a b) :
    BandMod A B a b ↔ CrossMod A B a b :=
  ⟨restrict ab DA DB AA BB,CompletedReadoutModulus.lift_band ab DA DB⟩

open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open ClosureTag (Inside)
open IntrinsicDirectedAnchor (intrinsic)

theorem integral_iff (ab : lt a b) (DA : Dense A a b) (DB : Dense B a b)
    (AA : Thin A a b) (BB : Thin B a b) (H : BandMod A B a b) :
    Integrates A a b ↔ Integrates B a b :=
  UniformTagReplacement.integrability_iff ab (restrict (weak ab) DA DB AA BB H) DA DB

theorem integral_exact (ab : lt a b) (DA : Dense A a b) (DB : Dense B a b)
    (AA : Thin A a b) (BB : Thin B a b) (H : BandMod A B a b) (W : Integrates B a b)
    {X Y : Point} (XI : Inside a b X) (YI : Inside a b Y) :
    Agree (intrinsic A XI YI) (intrinsic B XI YI) :=
  UniformTagReplacement.intrinsic_exact ab (restrict (weak ab) DA DB AA BB H) DA W XI YI

#print axioms inDomain
#print axioms near_rational_points
#print axioms restrict
#print axioms exact
#print axioms integral_iff
#print axioms integral_exact
end ReadoutModulusConverse
