import CompletedControlledMap0305
import CompletedSignedQuotientForward0255
set_option autoImplicit false
namespace CoefficientPole.ControlledMapOrder0305
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Sep Upper Lower)
open NamedContinuity (Center clip)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedQuotient (Controlled name)
open SignedOrderCore (positive oneRep)
open WindowSlope (le)
open AnchoredMean (Up)

def Rate (f : Value → Value) (a b : Value) : Prop :=
  ∀ k : Int, 0<k → ∃ j : Int, 0<j ∧ ∀ x y,
    InWindow x a b → InWindow y a b → Sep k x y → Sep j (f x) (f y)

def ReverseRate (f : Value → Value) (a b : Value) : Prop :=
  ∀ k : Int, 0<k → ∃ j : Int, 0<j ∧ ∀ x y,
    InWindow x a b → InWindow y a b → Sep k x y → Sep j (f y) (f x)

theorem quantitative {a b : Value} {f : Value → Value} {U V : Family}
    (SU : Supply U) (SV : Supply V) (S : ∃ r, Upper U r ∧ Lower V r)
    {flip : Bool}
    (R : ∀ k : Int, 0<k → ∃ j : Int, 0<j ∧ ∀ x y, InWindow x a b → InWindow y a b →
      Sep k x y → if flip then Sep j (f y) (f x) else Sep j (f x) (f y)) :
    if flip then Up (name a b f V) (name a b f U) else Up (name a b f U) (name a b f V) := by
  obtain ⟨r,UR,RV⟩ := S
  obtain ⟨k,m,K,M,C⟩ := CompletedDisplacementMargin0115.positiveReadings SU SV UR RV
  obtain ⟨j,J,D⟩ := R k K
  obtain ⟨n,N⟩ := oneRep M
  change m=Int.ofNat n+1 at N
  have E {F : Family} {w : Value} (W : Late (name a b f F) n w) :
      ∃ x, InWindow x a b ∧ Close m F (constant x) ∧ w=f x := by
    obtain ⟨i,I,x,X,C,E⟩ := W
    exact ⟨x,X,clip M (N ▸ Int.add_le_add_right (Int.ofNat_le.mpr I) _) C,E⟩
  cases flip
  · refine ⟨j,J,n,fun x y X Y => ?_⟩
    obtain ⟨u,WU,CU,rfl⟩ := E X
    obtain ⟨v,WV,CV,rfl⟩ := E Y
    exact D _ _ WU WV (C u v CU CV)
  · refine ⟨j,J,n,fun y x Y X => ?_⟩
    obtain ⟨u,WU,CU,rfl⟩ := E X
    obtain ⟨v,WV,CV,rfl⟩ := E Y
    exact D _ _ WU WV (C u v CU CV)

/-- A certified positive rational separation rate gives a real
    separating cut between independently completed image names. -/
theorem forward {a b : Value} {f : Value → Value} {U V : Family}
    (O : le a b) (H : Controlled f a b) (HU : Center a b U) (HV : Center a b V)
    (S : ∃ r, Upper U r ∧ Lower V r) (D : Rate f a b) :
    ∃ r, Upper (name a b f U) r ∧ Lower (name a b f V) r := by
  obtain ⟨US,UC⟩ := CompletedControlledMap0305.ready O H HU
  obtain ⟨VS,VC⟩ := CompletedControlledMap0305.ready O H HV
  exact CompletedSignedQuotientForward0255.separator US VS UC VC
    (quantitative (flip:=false) HU.1 HV.1 S D)

theorem backward {a b : Value} {f : Value → Value} {U V : Family}
    (O : le a b) (H : Controlled f a b) (HU : Center a b U) (HV : Center a b V)
    (S : ∃ r, Upper U r ∧ Lower V r) (D : ReverseRate f a b) :
    ∃ r, Upper (name a b f V) r ∧ Lower (name a b f U) r := by
  obtain ⟨US,UC⟩ := CompletedControlledMap0305.ready O H HU
  obtain ⟨VS,VC⟩ := CompletedControlledMap0305.ready O H HV
  exact CompletedSignedQuotientForward0255.separator VS US VC UC
    (quantitative (flip:=true) HU.1 HV.1 S D)

#print axioms quantitative
#print axioms forward
#print axioms backward
end CoefficientPole.ControlledMapOrder0305
