import OrdinaryDirectedHeight
import VisibleConservative
set_option autoImplicit false
namespace VisibleDirectedHeight
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open MovingWindow (atom)
open OrdinaryFreeSeam (Integrates)
open OrdinaryHeightCriterion (UpperBound)
open OrdinarySignedFootprint (reflected low)
open OrdinarySuperlevel (high)
open OrdinaryDirectedUnion (Directed union)
open OrdinaryDirectedHeight (UniformVanishes widen)
open VisibleConservative (visible support)
open ConservativeTags (translate)
variable {ι : Type} {a b : Value}

theorem directed (G : Graph) (F : ι → Graph) (d : Directed F) :
    Directed (fun i=>visible G (F i)) := by
  intro i j
  obtain ⟨k,p,q⟩ := d i j
  refine ⟨k,?_,?_⟩
  · intro t v s
    exact s.elim Or.inl (fun ⟨h,b⟩=>.inr ⟨p _ _ h,b⟩)
  intro t v s
  exact s.elim Or.inl (fun ⟨h,b⟩=>.inr ⟨q _ _ h,b⟩)

theorem pointwise (G : Graph) (F : ι → Graph) (i₀ : ι) (t v : Value) :
    visible G (union F) t v ↔ union (fun i=>visible G (F i)) t v := by
  constructor
  · rintro (z|⟨⟨i,e⟩,h⟩)
    · exact ⟨i₀,.inl z⟩
    exact ⟨i,.inr ⟨e,h⟩⟩
  rintro ⟨i,z|⟨e,h⟩⟩
  · exact .inl z
  exact .inr ⟨⟨i,e⟩,h⟩

private theorem uniform_mono {S T : ι → Value → Prop} (inc : ∀ i t,S i t → T i t)
    (v : UniformVanishes T a b) : UniformVanishes S a b := by
  intro j hj
  obtain ⟨n,h⟩ := v j hj
  exact ⟨n,fun i k p w q=>h i k p w (widen (inc i) q)⟩

/-- No totality or pointwise regularity of the baseline is assumed.
    Bounds and uniform widths are checked only at the support-visible stages. -/
theorem exact {G : Graph} (F : ι → Graph) (d : Directed F) (i₀ : ι)
    (g : Integrates G a b) (zero : ∀ t,union F t (atom 0)) :
    Integrates (translate G (union F)) a b ↔
      (∃ M : Int,0<M ∧ ∀ i,UpperBound (visible G (F i)) M a b) ∧
      (∃ N : Int,0<N ∧ ∀ i,UpperBound (reflected (visible G (F i))) N a b) ∧
      ∀ H : Value,0<H.v →
        UniformVanishes (fun i t=>support G t ∧ high (F i) H t) a b ∧
        UniformVanishes (fun i t=>support G t ∧ low (F i) H t) a b := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  have z : ∀ t,union (fun i=>visible G (F i)) t (atom 0) := fun _=>⟨i₀,.inl rfl⟩
  have vu : Integrates (visible G (union F)) a b ↔
      Integrates (union (fun i=>visible G (F i))) a b :=
    OrdinaryPointEdit.congr (pointwise G F i₀)
  have s : RelationalTail.Supply (ordinary (visible G (union F)) a b) :=
    OrdinaryTag.supply.mpr ⟨ab,fun t _ _ l r x y=>⟨t,atom 0,l,r,x,y,.inl rfl⟩⟩
  have c : RelationalTail.Cauchy (ordinary (visible G (union F)) a b) ↔
      Integrates (visible G (union F)) a b :=
    ⟨fun h=>⟨s,CleanCut.cut s h⟩,fun h=>MixedCriterion.law h.2⟩
  apply (VisibleConservative.exact zero g).trans
  apply c.trans
  apply vu.trans
  apply (OrdinaryDirectedHeight.exact _ (directed G F d) i₀ ab z).trans
  constructor
  · rintro ⟨p,q,h⟩
    exact ⟨p,q,fun H e=>⟨uniform_mono (fun i t=>(VisibleConservative.high_mask H e t).mpr) (h H e).1,
      uniform_mono (fun i t=>(VisibleConservative.low_mask H e t).mpr) (h H e).2⟩⟩
  rintro ⟨p,q,h⟩
  exact ⟨p,q,fun H e=>⟨uniform_mono (fun i t=>(VisibleConservative.high_mask H e t).mp) (h H e).1,
    uniform_mono (fun i t=>(VisibleConservative.low_mask H e t).mp) (h H e).2⟩⟩

#print axioms directed
#print axioms pointwise
#print axioms exact
end VisibleDirectedHeight

