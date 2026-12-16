import FormedEndpointStability0235
import ParametricMesh0230
import RationalMeshMean0235
set_option autoImplicit false
namespace CoefficientPole.JointNormalizedMeans0250
open ModulusZone (Value)
open RationalDensity (Graph)
open RelationalTail (Family Late Supply Cauchy Upper Lower lower_cutoff)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open MetricChart (Close)
open MovingWindow (atom Near)
open CutAudit (lt)
open FreeSeam (Block)
open ParametricMesh0230 (jointRead)
open PrimitiveRate (formed)
open AnchoredMean (Up)
open AdjacentSplice (Same same_trans)
open RationalMeshMean0235 (mean)
open NamedJointQuotient (pin)
open EndpointMotion (add)
open OrientedCut (neg)

def readings (g : Value → Graph) (a b : Value) (X U V : Family) : Family :=
  fun i z => ∃ x u v w, InWindow x a b ∧ InWindow u a b ∧ InWindow v a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) U (constant u) ∧
    Close (Int.ofNat i+1) V (constant v) ∧ lt u v ∧
    Block (g x) a b (Int.ofNat i+1) u v w ∧ z = mean u v w

def divided (U V W : Family) := formed U (constant (atom 0)) V W

private theorem scale {u v w : Value} (H : lt u v) :
    Same (area u v (mean u v w)) (add w (neg (atom 0))) := by
  have P : Same (area u v (mean u v w)) w := by
    rw [TernarySecantControl0215.areaEq]
    exact same_trans (by simp [Same,mean,RealLinear.mul,Int.mul_assoc])
      (CancelledHoleAudit2325.cancel_mul_inv (SymbolicResidual0015.disp u v) w
        (Int.ne_of_gt (RationalMeshMean0235.positiveGap H)))
  exact same_trans P (by simp [Same,add,AdjacentSplice.plus,neg,atom])

theorem supply {g : Value → Graph} {a b : Value} {X U V : Family}
    (S : Supply (jointRead g a b X U V)) : Supply (readings g a b X U V) := by
  intro n
  obtain ⟨w,i,I,x,u,v,WX,WU,WV,CX,CU,CV,UV,B⟩ := S n
  exact ⟨_,i,I,x,u,v,w,WX,WU,WV,CX,CU,CV,UV,B,rfl⟩

theorem toPinned {g : Value → Graph} {a b : Value} {X U V : Family} {i : Nat} {z : Value}
    (Z : Late (readings g a b X U V) i z) :
    Late (divided (pin a b U) (pin a b V) (jointRead g a b X U V)) i z := by
  obtain ⟨m,I,x,u,v,w,WX,WU,WV,CX,CU,CV,UV,B,rfl⟩ := Z
  exact PrimitiveRate.late.mpr ⟨u,atom 0,v,w,⟨m,I,u,WU,CU,rfl⟩,⟨i,Nat.le_refl _,rfl⟩,
    ⟨m,I,v,WV,CV,rfl⟩,⟨m,I,x,u,v,WX,WU,WV,CX,CU,CV,UV,B⟩,UV,scale UV⟩

private theorem subset {A B : Family} (CB : Cauchy B) (E : ∀ i z, Late A i z → Late B i z) :
    Cauchy A ∧ Agree A B := by
  refine ⟨?_,?_,?_⟩ <;> intro k K <;> obtain ⟨i,I⟩ := CB k K
  · exact ⟨i,fun x y X Y => I x y (E _ _ X) (E _ _ Y)⟩
  · exact ⟨i,fun x y X Y => I x y (E _ _ X) Y⟩
  · exact ⟨i,fun x y X Y => I x y X (E _ _ Y)⟩

theorem agrees {g : Value → Graph} {a b : Value} {X U V : Family}
    (O : le a b) (HU : Center a b U) (HV : Center a b V)
    (Z : ∃ r, Upper U r ∧ Lower V r)
    (S : Supply (jointRead g a b X U V)) (C : Cauchy (jointRead g a b X U V)) :
    Supply (readings g a b X U V) ∧ Cauchy (readings g a b X U V) ∧
    Agree (readings g a b X U V) (divided U V (jointRead g a b X U V)) := by
  have US := NamedJointQuotient.supply O HU
  have VS := NamedJointQuotient.supply O HV
  have UA := NamedJointQuotient.agreement (a:=a) (b:=b) HU.1 HU.2.1
  have VA := NamedJointQuotient.agreement (a:=a) (b:=b) HV.1 HV.2.1
  have UC := (NamedGraph.trans HU.1 ⟨UA.2,UA.1⟩ UA).1
  have VC := (NamedGraph.trans HV.1 ⟨VA.2,VA.1⟩ VA).1
  obtain ⟨r,UR,VR⟩ := Z
  have UV := NamedPositiveWidth.cutoff UR VR
  have P := NamedPositiveWidth.cutoff ((FixedSorted.both HU.1 US UA r).2.mp UR)
    ((FixedSorted.both HV.1 VS VA r).1.mp VR)
  have W := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have R : Cauchy (divided (pin a b U) (pin a b V) (jointRead g a b X U V)) :=
    PrimitiveCut.cauchy W.1 S UC VC W.2.1 C P
  obtain ⟨RC,RA⟩ := subset R (fun _ _ => toPinned)
  have E := FormedEndpointStability0235.endpoints HU.1 HV.1 HU.2.1 HV.2.1 US VS UC VC W.1 S W.2.1 C UV P UA VA
  exact ⟨supply S,RC,NamedGraph.trans (PrimitiveRate.supply US W.1 VS S P) RA ⟨E.2,E.1⟩⟩

/-- Substituting any agreeing named integral leaves the divided increment
    unchanged. Integral values and widths may be sampled independently. -/
theorem recode {U V W J : Family} (SU : Supply U) (SV : Supply V) (CU : Cauchy U) (CV : Cauchy V)
    (SW : Supply W) (SJ : Supply J) (CW : Cauchy W) (CJ : Cauchy J) (P : Up U V)
    (G : Agree W J) :
    Agree (divided U V W) (divided U V J) := by
  have Z := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have RW := PrimitiveIncrement.below CW Z.2.1
  have E : Agree (PrimitiveIncrement.difference W (constant (atom 0))) W := by
    apply CofinalSameAgreement0215.agree RW CW
    intro n
    obtain ⟨w,R⟩ := SW n
    exact ⟨add w (neg (atom 0)),w,PrimitiveIncrement.late.mpr ⟨_,_,R,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,
      R,by simp [Same,add,AdjacentSplice.plus,neg,atom]⟩
  exact CompletedIntegralMeans0235.meansAgree SU SV CU CV Z.1 SW SJ Z.2.1 CW CJ P
    (NamedGraph.trans SW E G)

theorem agreesRecode {g : Value → Graph} {a b : Value} {X U V J : Family}
    (O : le a b) (HU : Center a b U) (HV : Center a b V)
    (Z : ∃ r, Upper U r ∧ Lower V r)
    (S : Supply (jointRead g a b X U V)) (C : Cauchy (jointRead g a b X U V))
    (SJ : Supply J) (CJ : Cauchy J) (E : Agree (jointRead g a b X U V) J) :
    Agree (readings g a b X U V) (divided U V J) := by
  have F := (agrees O HU HV Z S C).2.2
  obtain ⟨r,UR,VR⟩ := Z
  have P := NamedPositiveWidth.cutoff UR VR
  have W := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  exact NamedGraph.trans (PrimitiveRate.supply HU.1 W.1 HV.1 S P) F
    (recode HU.1 HV.1 HU.2.1 HV.2.1 S SJ C CJ P E)

#print axioms toPinned
#print axioms agrees
#print axioms recode
#print axioms agreesRecode
end CoefficientPole.JointNormalizedMeans0250

