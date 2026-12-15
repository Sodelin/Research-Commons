import AffineSaturatedTransport
set_option autoImplicit false
namespace AffineSaturationEquivalence
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Sat Same same_trans)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Supply)
open NamedGraph (Agree)
variable {G : Graph} {a b : Value}

theorem supply :
    Supply (ordinary (Sat G) a b) ↔ Supply (ordinary G a b) := by
  constructor
  · intro h n
    obtain ⟨_,i,ni,p⟩ := h n
    obtain ⟨v,q,_⟩ := AffineSaturatedTransport.strip p
    exact ⟨v,i,ni,q⟩
  · intro h n
    obtain ⟨v,i,ni,p⟩ := h n
    exact ⟨v,i,ni,AffineSaturatedTransport.expand p⟩

theorem reflects (g : Integrates (Sat G) a b) :
    Integrates G a b ∧ Agree (ordinary G a b) (ordinary (Sat G) a b) := by
  have h := supply.mp g.1
  have q : AffineTaggedTransport.MonotoneMatch (ordinary G a b) (ordinary (Sat G) a b) := by
    intro n
    refine ⟨n,?_⟩
    rintro v ⟨i,ni,p⟩
    exact ⟨v,⟨i,ni,AffineSaturatedTransport.expand p⟩,rfl⟩
  have e := AffineTaggedTransport.agree_match (MixedCriterion.law g.2) q
  exact ⟨⟨h,CleanCut.cut h (NamedGraph.trans g.1 e ⟨e.2,e.1⟩).1⟩,e⟩

theorem exact :
    Integrates (Sat G) a b ↔ Integrates G a b :=
  ⟨fun g=>(reflects g).1,fun g=>(AffineSaturatedTransport.integral g).1⟩

theorem idempotent (x v : Value) :
    Sat (Sat G) x v ↔ Sat G x v := by
  constructor
  · rintro ⟨z,w,⟨q,u,g,h,j⟩,k,t⟩
    exact ⟨q,u,g,same_trans h k,same_trans j t⟩
  · intro h
    exact ⟨x,v,h,rfl,rfl⟩

theorem dense : RationalDensity.Dense (Sat G) a b ↔ RationalDensity.Dense G a b := by
  constructor
  · intro h t p q atb tbb pt tq
    obtain ⟨x,y,ax,xb,px,xq,z,w,g,e,_⟩ := h t p q atb tbb pt tq
    exact ⟨z,w,GaugeReplay.carryLe rfl e.symm ax,GaugeReplay.carryLe e.symm rfl xb,
      GaugeReplay.carryLt rfl e.symm px,GaugeReplay.carryLt e.symm rfl xq,g⟩
  · intro h t p q atb tbb pt tq
    obtain ⟨x,y,ax,xb,px,xq,g⟩ := h t p q atb tbb pt tq
    exact ⟨x,y,ax,xb,px,xq,x,y,g,rfl,rfl⟩

#print axioms dense
#print axioms supply
#print axioms reflects
#print axioms exact
#print axioms idempotent
end AffineSaturationEquivalence
