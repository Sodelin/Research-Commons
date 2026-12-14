import RightAnchor
set_option autoImplicit false
namespace AnchorCriterion
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open AdjacentSplice (Sat)
open ReverseLocal (atPoint Local)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

theorem nodes_supplied (h : Local P G a b)
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v)
    (sl : Supply (atPoint P a)) :
    ∀ t, WindowSlope.le a t → WindowSlope.le t b → Supply (atPoint P t) := by
  intro t at' tb
  have hl : Local P G a t := by
    intro j hj
    obtain ⟨n,u⟩ := h j hj
    refine ⟨n,?_⟩
    intro D S d s l r i v al rt
    apply u D S d s l r i v al
    have p := scale d tb
    have q := scale b.pos rt
    apply unscale t.pos
    simp only [slide,timesComm,switch] at p q ⊢
    exact tri q p
  have ok : ∀ x : Value, a.v*x.d<x.v*a.d → x.v*t.d<t.v*x.d → ∃ v, Sat G x v := by
    intro x ax xt
    apply tags x ax
    have p := scale x.pos tb
    have q := ltScale b.pos xt
    apply ltUnscale t.pos
    simp only [slide,timesComm,switch] at p q ⊢
    exact tri (show _+1≤_ from q) p
  intro m
  obtain ⟨_,i,w⟩ := RightAnchor.continue_from hl at' ok 1 (positive 0) m
  obtain ⟨x,hx⟩ := sl i
  obtain ⟨y,hy,_⟩ := w x hx
  exact ⟨y,hy⟩

theorem criterion (sl : Supply (atPoint P a)) (cr : Cauchy (atPoint P b))
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v) :
    Local P G a b ↔ EndpointPairs.Good P G a b ∧
    ∀ t, WindowSlope.le a t → WindowSlope.le t b → Cauchy (atPoint P t) := by
  refine ⟨fun h => ⟨?_,RightAnchor.nodes h tags cr⟩,
    fun g => EndpointTest.to_local (EndpointPairs.transition g.2 g.1)⟩
  intro j hj
  obtain ⟨n,p⟩ := h j hj
  refine ⟨n,?_⟩
  intro D S d s l r t v al rb lr e fine g m
  have tag : l≤t ∧ t≤r := by
    rcases e with u|u
    · rw [u];exact ⟨refl _,weak lr⟩
    · rw [u];exact ⟨weak lr,refl _⟩
  have step : EndpointTest.Step (atPoint P ⟨l,D,d⟩) (atPoint P ⟨r,D,d⟩) D S j (r-l) v :=
    p D S d s l r t v al rb tag.1 tag.2 fine g
  obtain ⟨i,w⟩ := DenseStarts.necessary d hj step m
  obtain ⟨x,hx⟩ := nodes_supplied h tags sl ⟨l,D,d⟩ al (tri (rightScale b.pos (weak lr)) rb) i
  obtain ⟨y,z,hy,hz,_,f⟩ := w x hx
  exact ⟨y,z,hy,hz,f⟩

#print axioms nodes_supplied
#print axioms criterion
end AnchorCriterion
