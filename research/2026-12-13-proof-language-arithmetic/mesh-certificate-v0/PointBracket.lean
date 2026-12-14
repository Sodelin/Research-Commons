import CenterTilt
import CenteredGraph
set_option autoImplicit false
namespace PointBracket
open ModulusZone (Value)
open CenterTilt (Bracket supplied middle edge)
open RelationalTail (Family Supply Cauchy Lower Upper)
open WindowSlope (le)
open CutAudit (lt Core)
open NamedGraph (constant)
open ReverseLocal (atPoint)
open CenteredGraph (Trap)
variable {a b : Value} {P : Value → Family} {G : Value → Value → Prop}

/-- Ordinary one-center tests on the whole interval. Bracket False
    means weak non-strict bounds on both slopes, even at coincidence.
    The graph must trap the proposed derivative at each completed point. -/
def AtEvery (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ X M V W, Supply X ∧ Cauchy X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      Supply M ∧ Cauchy M ∧ Core V W ∧ (∃ v, V v) ∧ (∃ w, W w) ∧
      Trap G a b L U V W ∧
      ∀ l u, V l → W u → ∃ p q, L p ∧ U q ∧
        (∀ x, le a x → lt p x → ¬U x →
          Bracket False (constant x) (atPoint P x) X M l u) ∧
        (∀ y, le y b → lt y q → ¬L y →
          Bracket False X M (constant y) (atPoint P y) l u)

theorem pointwise (h : AtEvery P G a b) : CenteredGraph.Pointwise P G a b := by
  intro L U c lo hi
  obtain ⟨X,M,V,W,sx,_,_,sm,_,d,⟨v,hv⟩,⟨w,hw⟩,trap,r⟩ := h L U c lo hi
  refine ⟨V,W,d,⟨v,hv⟩,⟨w,hw⟩,trap,?_,?_⟩
  · intro l vl
    obtain ⟨p,q,f,g,A,B⟩ := r l w vl hw
    exact ⟨p,q,_,f,g,supplied sx sm l,
      fun x ax px nx => (CenterTilt.lower (A x ax px nx) (edge P x l) (middle X M l)).1,
      fun y yb yq ny => (CenterTilt.lower (B y yb yq ny) (middle X M l) (edge P y l)).1⟩
  intro u wu
  obtain ⟨p,q,f,g,A,B⟩ := r v u hv wu
  exact ⟨p,q,_,f,g,OrientedCut.supply (supplied sx sm u),
    fun x ax px nx => (CenterTilt.upper (A x ax px nx) (edge P x u) (middle X M u)).1,
    fun y yb yq ny => (CenterTilt.upper (B y yb yq ny) (middle X M u) (edge P y u)).1⟩

theorem common (ab : lt a b) (dense : DenseGauge.Dense G a b) (h : AtEvery P G a b)
    (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → GaugeBar.Bar x y) :
    SecantBand.Common P G a b :=
  CenteredGraph.common ab dense (pointwise h) s bars

#print axioms pointwise
#print axioms common
end PointBracket
