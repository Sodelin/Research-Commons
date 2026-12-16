import TubeIntegral
import LocalLayerForwardFTC0235
set_option autoImplicit false
namespace CoefficientPole.LocalLayerSupply0240
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late)
open RateGate (Ready)
open WindowSlope (le)
open CutAudit (lt)
open RationalDensity (Dense)
open TubeFTC (NameGraph Accept Domain graph solid)
open TubeUniform (DenseLayers Fine Uniform)
open GridReadout (Tube)
open CutHost (rat)

/-- It suffices that densely many admitted ordinates have supplied
    Cauchy names. Other admitted names need not be Cauchy, and global
    uniform continuity is not part of this density premise. -/
def ReadyDomain (H : NameGraph) (a b : Value) : Prop :=
  ∀ t p q, le a t → le t b → lt p t → lt t q →
    ∃ x V, le a x ∧ le x b ∧ lt p x ∧ lt x q ∧ H x V ∧ Ready V

def carrier (H : NameGraph) (x _ : Value) : Prop :=
  ∃ V, Accept H x V

theorem carrierDense {H : NameGraph} {a b : Value} (D : Domain H a b) :
    Dense (carrier H) a b := by
  intro t p q AT TB PT TQ
  obtain ⟨x,V,AX,XB,PX,XQ,W⟩ := D t p q AT TB PT TQ
  exact ⟨x,x,AX,XB,PX,XQ,V,W⟩

/-- Restrict supplied-tag density to any positive-width rational
    subinterval. Strict interior tags suffice, even when the query
    itself is at a closed endpoint of the bracket. -/
theorem restrictDomain {H : NameGraph} {a b c d : Value}
    (D : Domain H a b) (AC : le a c) (CD : lt c d) (DB : le d b) :
    Domain H c d := by
  have C : Dense (carrier H) c d :=
    FreeReflection.interior (carrierDense D) AC CD DB (fun _ _ _ _ H => H)
  intro t p q CT TD PT TQ
  obtain ⟨x,_,CX,XD,PX,XQ,V,W⟩ := C t p q CT TD PT TQ
  exact ⟨x,V,CX,XD,PX,XQ,W⟩

theorem readyOfDomain {H : NameGraph} {a b : Value} (D : Domain H a b)
    (R : ∀ x V, le a x → le x b → Accept H x V → Cauchy V) : ReadyDomain H a b := by
  intro t p q AT TB PT TQ
  obtain ⟨x,V,AX,XB,PX,XQ,W⟩ := D t p q AT TB PT TQ
  exact ⟨x,V,AX,XB,PX,XQ,W.1,W.2,R x V AX XB W⟩

theorem denseLayers {H : NameGraph} {a b : Value} (D : ReadyDomain H a b) :
    DenseLayers H a b := by
  intro k K t p q AT TB PT TQ
  obtain ⟨x,V,AX,XB,PX,XQ,HX,S,C⟩ := D t p q AT TB PT TQ
  obtain ⟨i,I⟩ := C k K
  obtain ⟨v,W⟩ := S i
  exact ⟨x,v,AX,XB,PX,XQ,V,⟨HX,S⟩,i,fun u U => ⟨I u v U W,I v u W U⟩⟩

/-- No Ready at the original window is needed: a certified Fine
    sub-bracket and local Ready-tag density construct its own integral. -/
theorem localIntegrable {H : NameGraph} {a b c d : Value}
    (D : Domain H a b) (AC : le a c) (CD : lt c d) (DB : le d b)
    (R : ∀ x V, le c x → le x d → Accept H x V → Cauchy V)
    (F : Fine H c d) : Ready (solid H c d (rat c) (rat d)) :=
  TubeUniform.whole CD (denseLayers (readyOfDomain (restrictDomain D AC CD DB) R)) F

/-- Pointwise named continuity on the certified sub-bracket can be
    used without assuming supplied or integrable names anywhere else. -/
theorem localFromUniform {H : NameGraph} {a b c d : Value}
    (D : Domain H a b) (AC : le a c) (CD : lt c d) (DB : le d b)
    (F : Uniform H c d) : Ready (solid H c d (rat c) (rat d)) :=
  TubeUniform.integrate CD (restrictDomain D AC CD DB) F


/-- One need not establish density independently at every layer:
    a cofinal collection of dense layers is sufficient, by clipping. -/
theorem denseOfCofinal {H : NameGraph} {a b : Value}
    (D : ∀ j : Int, 0<j → ∃ k : Int, j≤k ∧ Dense (graph H k) a b) :
    DenseLayers H a b := by
  intro j J t p q AT TB PT TQ
  obtain ⟨k,K,C⟩ := D j J
  obtain ⟨x,v,AX,XB,PX,XQ,V⟩ := C t p q AT TB PT TQ
  exact ⟨x,v,AX,XB,PX,XQ,TubeFTC.clip J K V⟩

theorem localFromCofinal {H : NameGraph} {a b : Value}
    (AB : lt a b) (F : Fine H a b)
    (D : ∀ j : Int, 0<j → ∃ k : Int, j≤k ∧ Dense (graph H k) a b) :
    Ready (solid H a b (rat a) (rat b)) :=
  TubeUniform.whole AB (denseOfCofinal D) F

#print axioms restrictDomain
#print axioms denseLayers
#print axioms localIntegrable
#print axioms localFromUniform
#print axioms denseOfCofinal
#print axioms localFromCofinal
end CoefficientPole.LocalLayerSupply0240
