import AffineTaggedTransport
set_option autoImplicit false
namespace AffineSaturatedTransport
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same Sat)
open PolynomialAffineCompiler (affine)
open RealLinear (mul)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RelationalTail (Supply)
open SignedOrderCore PairArithmetic
variable {G H : Graph} {x y v r s : Value} {k : Int}

theorem expand (e : Sum G k x y v) : Sum (Sat G) k x y v := by
  induction e with
  | leaf a b c d t => exact .leaf a b c d ⟨_,_,t,rfl,rfl⟩
  | join _ _ p q => exact .join p q

theorem strip (e : Sum (Sat G) k x y v) : ∃ w, Sum G k x y w ∧ Same v w := by
  induction e with
  | leaf a b c d t =>
    obtain ⟨z,w,p,q,e⟩ := t
    exact ⟨_,.leaf a b (GaugeReplay.carryLe rfl q.symm c) (GaugeReplay.carryLe q.symm rfl d) p,
      GaugeReplay.carryArea rfl rfl e.symm⟩
  | join _ _ l r =>
    obtain ⟨x,p,q⟩ := l
    obtain ⟨y,e,f⟩ := r
    exact ⟨_,.join p e,GaugeReplay.carryAdd q f⟩

theorem integral (g : Integrates G x y) :
    Integrates (Sat G) x y ∧ Agree (ordinary (Sat G) x y) (ordinary G x y) := by
  have s : Supply (ordinary (Sat G) x y) := by
    intro n
    obtain ⟨x,i,ni,p⟩ := g.1 n
    exact ⟨x,i,ni,expand p⟩
  have q : AffineTaggedTransport.MonotoneMatch (ordinary (Sat G) x y) (ordinary G x y) := by
    intro n
    refine ⟨n,?_⟩
    rintro x ⟨i,ni,p⟩
    obtain ⟨y,t,e⟩ := strip p
    exact ⟨y,⟨i,ni,t⟩,e⟩
  have e := AffineTaggedTransport.agree_match (MixedCriterion.law g.2) q
  exact ⟨⟨s,CleanCut.cut s (NamedGraph.trans g.1 e ⟨e.2,e.1⟩).1⟩,e⟩

def AliasMatches (r s : Value) (H G : Graph) :=
  ∀ t w, H t w → ∃ u z,G z u ∧ Same z (affine r s t) ∧ Same w (mul u s)

theorem to_matches (p : AliasMatches r s H G) : AffineTaggedTransport.Matches r s H (Sat G) := by
  intro t w h
  obtain ⟨u,z,g,a,b⟩ := p t w h
  exact ⟨u,⟨z,u,g,a,rfl⟩,b⟩

theorem recover_pos (p : AliasMatches r s H G) (hs : 0<s.v)
    (h : Supply (ordinary H x y)) (g : Integrates G (affine r s x) (affine r s y)) :
    Integrates H x y ∧ Agree (ordinary H x y) (ordinary G (affine r s x) (affine r s y)) := by
  have z := integral g
  have q := AffineTaggedTransport.recover_pos (to_matches p) hs h z.1
  exact ⟨q.1,NamedGraph.trans z.1.1 q.2 z.2⟩

private theorem mirror {F H : RelationalTail.Family} (r : Agree F H) :
    Agree (OrientedCut.reverse F) (OrientedCut.reverse H) := by
  have h {U V : RelationalTail.Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (OrientedCut.reverse V) (OrientedCut.reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h r.2,h r.1⟩

theorem recover_neg (p : AliasMatches r s H G) (hs : s.v<0)
    (h : Supply (ordinary H x y)) (g : Integrates G (affine r s y) (affine r s x)) :
    Integrates H x y ∧ Agree (ordinary H x y) (OrientedCut.reverse (ordinary G (affine r s y) (affine r s x))) := by
  have z := integral g
  have q := AffineTaggedTransport.recover_neg (to_matches p) hs h z.1
  exact ⟨q.1,NamedGraph.trans (OrientedCut.supply z.1.1) q.2 (mirror z.2)⟩

#print axioms expand
#print axioms strip
#print axioms integral
#print axioms recover_pos
#print axioms recover_neg
end AffineSaturatedTransport
