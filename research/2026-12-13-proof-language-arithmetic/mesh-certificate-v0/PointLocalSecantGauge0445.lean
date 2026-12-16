import CompletedGauge
import GenericUniformFTC0430
set_option autoImplicit false
namespace CoefficientPole.PointLocalSecantGauge0445
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (Core lt)
open WindowSlope (le)
open RealGrid (guess Tagged)
open ExpUniform0420 (HeightWindow)
open MetricChart (Close)
open RealTagTree0420 (Graph)
open GenericUniformFTC0430 (secant)
open CompletedGauge (Division)
open RelationalTail (Sep)

/-- The radius may depend on the center, not on a chosen computation
    of its value. Derivative ordinates are still an admitted relation. -/
def LocalDerivative (G : Graph) (P : Point → Point) (a b : Value) : Prop :=
  ∀ T, HeightWindow a b T → ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ A B V : Point,
    HeightWindow a b A → HeightWindow a b B → less A B → G T V →
    Close m (guess T) (guess A) → Close m (guess T) (guess B) →
    Close e (guess V) (secant P A B)

def Admitted (G : Graph) (P : Point → Point) (e : Int) (x y : Value) : Prop :=
  lt x y → ∃ T V : Point, RealGrid.Fine 1 (rat x) (rat y) ∧ Tagged (rat x) T (rat y) ∧ G T V ∧
    Close e (guess V) (secant P (rat x) (rat y))

private theorem chartRat {a b x : Value} (AX : le a x) (XB : le x b) :
    HeightWindow a b (rat x) :=
  ⟨fun H => Int.not_lt.mpr AX (CutHost.embed.mp H),
    fun H => Int.not_lt.mpr XB (CutHost.embed.mp H)⟩

/-- A pointwise local derivative yields a finite exact leaf certificate
    when the stated bisection bar is available. No uniform derivative
    radius is assumed or claimed. -/
theorem divide {G : Graph} {P : Point → Point} {a b : Value}
    (AB : le a b) (B : GaugeBar.Bar a b) (D : LocalDerivative G P a b)
    (S : ∀ T, HeightWindow a b T → ∃ V, G T V)
    {e : Int} (E : 0<e) : Division (Admitted G P e) a b := by
  apply CompletedGauge.cousin AB (by decide : (0:Int)<1) B
  intro L U C lo hi
  obtain ⟨p0,P0⟩ := (rat a).left
  obtain ⟨q0,Q0⟩ := (rat b).right
  let T : Point := ⟨L,U,C,⟨p0,lo p0 P0⟩,⟨q0,hi q0 Q0⟩⟩
  have HT : HeightWindow a b T := by
    constructor
    · intro H
      obtain ⟨p,A,P⟩ := C.right a (CutHost.right.mp H)
      exact C.apart p (lo p A) P
    · intro H
      obtain ⟨q,B,Q⟩ := C.left b (CutHost.left.mp H)
      exact C.apart q Q (hi q B)
  obtain ⟨m,M,H⟩ := D T HT e E
  obtain ⟨p,q,PL,QU,N⟩ := CutMesh.narrow C (lo p0 P0) (hi q0 Q0) M
  obtain ⟨V,TV⟩ := S T HT
  refine ⟨p,q,PL,QU,fun x y AX XY YB PX YQ NX NY small strict => ?_⟩
  have XQ := TubePatch.larger XY YQ
  have PY := TubePatch.smaller PX XY
  have TX : Close m (guess T) (guess (rat x)) := RealFineClose0420.common M PL QU PX XQ N
  have TY : Close m (guess T) (guess (rat y)) := RealFineClose0420.common M PL QU PY YQ N
  have tag : Tagged (rat x) T (rat y) :=
    ⟨fun _ h => (C.locate _ _ h).resolve_right NX,fun _ h => (C.locate _ _ h).resolve_left NY⟩
  exact ⟨T,V,RealGrid.fine_rat (by decide) strict small,tag,TV,H (rat x) (rat y) V (chartRat AX (FamilyFTC.trans XY YB))
    (chartRat (FamilyFTC.trans AX XY) YB) (CutHost.embed.mpr strict) TV TX TY⟩

#print axioms divide
end CoefficientPole.PointLocalSecantGauge0445
