import RepresentedLocalReadout1755
set_option autoImplicit false
namespace CompletedReadoutModulus
open ModulusZone (Value)
open RelationalTail (Family Supply Late lower_cutoff)
open MetricChart (Close)
open MovingWindow (Near)
open MixedMesh (stage)
open NamedGraph (constant Agree)
open CutHost (Point)
open RationalDensity (Graph)
open UniformTagReplacement (CrossMod)
open RepresentedLocalReadout (readings)
open SignedOrderCore PairArithmetic
variable {P Q T : Family} {a b : Value} {A B : Graph} {X Y : Point}

theorem reverse {j : Int} (H : Close j P Q) : Close j Q P := by
  obtain ⟨n,H⟩ := H
  exact ⟨n,fun x y X Y=>let K:=H y x Y X; ⟨K.2,K.1⟩⟩

theorem relax {j k : Int} (hj : 0<j) (h : j≤k) (C : Close k P Q) : Close j P Q := by
  obtain ⟨n,C⟩ := C
  exact ⟨n,fun x y H K=>FiniteModulusSum.monotone hj h (C x y H K)⟩

theorem join {j : Int} (S : Supply Q) (L : Close (2*j) P Q) (R : Close (2*j) Q T) :
    Close j P T := by
  obtain ⟨n,L⟩ := L
  obtain ⟨m,R⟩ := R
  refine ⟨n+m,?_⟩
  intro x z X Z
  obtain ⟨y,Y⟩ := S (n+m)
  have Y₁ := lower_cutoff (Nat.le_add_right n m) Y
  have Y₂ := lower_cutoff (Nat.le_add_left m n) Y
  exact TubeAtlas.near_join (L x y (lower_cutoff (Nat.le_add_right n m) X) Y₁)
    (R y z Y₂ (lower_cutoff (Nat.le_add_left m n) Z))

theorem constants {j : Int} {x y : Value} (H : Close j (constant x) (constant y)) :
    Near j x y := by
  obtain ⟨n,W⟩ := H
  exact W x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩

private theorem stage_le {i n : Nat} (p : i≤n) : stage i≤stage n := by
  have t : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

private theorem half_rank {k : Int} (hk : 0<k) : 2*k≤2*(2*k) := by
  have h := mulPos (positive 1) hk
  have H := (FiniteModulusSum.int_sum _ _ h h).1
  rw [show (2:Int)*(2*k)=(2*k)+(2*k) from by
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]] 
  exact H

/-- The rational cross-modulus transports to actual represented readouts
    with an explicit rank multiplier of four for margin splitting. No
    sampled trajectory or family of chosen outputs is introduced. -/
theorem lift (C : CrossMod A B a b) :
    ∀ j : Int,0<j → ∃ k : Int,0<k ∧
      ∀ X Y,Close k (RealGrid.guess X) (RealGrid.guess Y) →
        Close j (readings A a b X) (readings B a b Y) := by
  intro j hj
  obtain ⟨k,hk,M⟩ := C j hj
  have h₂ := mulPos (positive 1) hk
  have h₄ := mulPos (positive 1) h₂
  refine ⟨2*(2*k),h₄,?_⟩
  intro X Y W
  obtain ⟨n,e⟩ := oneRep h₄
  change 2*(2*k)=stage n at e
  refine ⟨n,?_⟩
  rintro u v ⟨i,ni,x,I,A',X'⟩ ⟨m,nm,y,J,B',Y'⟩
  have p := relax h₄ (e.symm ▸ stage_le ni) X'
  have q := relax h₄ (e.symm ▸ stage_le nm) Y'
  have C' := join (RealGrid.supply X) (reverse p) W
  have D' := join (RealGrid.supply Y) C' (relax h₂ (half_rank hk) q)
  exact M x y u v I J A' B' (constants D')

/-- Comparison survives replacing either family with any agreeing
    supplied name; useful for the previously verified cut-band reads. -/
theorem recode {j : Int} (hj : 0<j) {P' Q' : Family}
    (SP : Supply P) (SQ : Supply Q)
    (L : Agree P' P) (R : Agree Q Q') (C : Close (2*(2*j)) P Q) :
    Close j P' Q' := by
  have H (k : Int) (hk : 0<k) {U V : Family} (A : Agree U V) : Close k U V := by
    obtain ⟨m,M⟩ := A.1 k hk
    obtain ⟨n,N⟩ := A.2 k hk
    refine ⟨m+n,?_⟩
    intro u v U V
    exact ⟨N v u (lower_cutoff (Nat.le_add_left n m) V) (lower_cutoff (Nat.le_add_left n m) U),
      M u v (lower_cutoff (Nat.le_add_right m n) U) (lower_cutoff (Nat.le_add_right m n) V)⟩
  have j₂ := mulPos (positive 1) hj
  have j₄ := mulPos (positive 1) j₂
  exact join SQ (join SP (H _ j₄ L) C) (H _ j₂ R)

open RationalDensity (Dense InDomain values)

/-- The established cut-band completion admits the explicit modulus too.
    Both representations are bridged by exact agreement, not identified
    as equal proof objects or as a chosen pointwise function. -/
theorem lift_band (ab : WindowSlope.le a b) (DA : Dense A a b) (DB : Dense B a b)
    (C : CrossMod A B a b) :
    ∀ j : Int,0<j → ∃ k : Int,0<k ∧
      ∀ X Y,InDomain a b X.L X.U → InDomain a b Y.L Y.U →
        Close k (RealGrid.guess X) (RealGrid.guess Y) →
        Close j (values A a b X.L X.U) (values B a b Y.L Y.U) := by
  intro j hj
  have j₄ := mulPos (positive 1) (mulPos (positive 1) hj)
  obtain ⟨k,hk,F⟩ := lift C (2*(2*j)) j₄
  refine ⟨k,hk,?_⟩
  intro X Y IX IY P
  have R := UniformTagReplacement.reverse C
  obtain ⟨S,_,L⟩ := RepresentedLocalReadout.full ab DA
    (CrossModulusComposition.compose DB C R) IX
  obtain ⟨T,_,Q⟩ := RepresentedLocalReadout.full ab DB
    (CrossModulusComposition.compose DA R C) IY
  exact recode hj S T ⟨L.2,L.1⟩ Q (F X Y P)

#print axioms reverse
#print axioms relax
#print axioms join
#print axioms constants
#print axioms lift
#print axioms recode
#print axioms lift_band
end CompletedReadoutModulus
