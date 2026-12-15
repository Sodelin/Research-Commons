import SpikeDivide
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

-- Local sample evidence, inherited by either child.
def Rich (J : Data) (X Y : Point) :=
  ∀ p q, X.U p → lt p q → Y.L q → ∃ T Z : Point, T.L p ∧ T.U q ∧ J T Z

theorem Rich.left (s : Rich J X Y) (r : less M Y) : Rich J X M :=
  fun _ _ l g u => s _ _ l g (to_left r u)

theorem Rich.right (s : Rich J X Y) (l : less X M) : Rich J M Y :=
  fun _ _ u g r => s _ _ (to_right l u) g r

-- A single large cell can use a least ordinate among finitely many
-- right-side readings. Comparisons are made only beneath double negation.
theorem minor (m : Menu J X Y P) (s : Rich J X Y) :
    ¬¬∃ T Z R, Tagged X T Y ∧ J T Z ∧ P R ∧ Dom (score X Y Z) R := by
  induction m with
  | @leaf X Y P h f =>
    intro bad
    obtain ⟨q,xq,yq⟩ := h
    obtain ⟨p,pq,xp⟩ := X.core.right q xq
    obtain ⟨T,Z,l,r,g⟩ := s p q xp pq yq
    have t : Tagged X T Y := ⟨fun _ a => CutAudit.down T.core (weak (CutAudit.separated X.core a xp)) l,
      fun _ b => CutAudit.up T.core (weak (CutAudit.separated Y.core yq b)) r⟩
    obtain ⟨R,u,_,e⟩ := f T Z t g
    exact bad ⟨T,Z,R,t,g,u,e⟩
  | @join X M Y P Q H a b g i j =>
    intro bad
    apply i (s.left b.ordered)
    rintro ⟨T,A,L,t,f,p,l⟩
    apply j (s.right a.ordered)
    rintro ⟨U,B,R,u,h,q,r⟩
    have d := g _ _ p q l.hi r.hi
    apply order_cases B A
    · intro e
      exact bad ⟨T,A,_,grow_left t b.ordered,f,d,
        (split_score X M Y A).1.chain (l.sum ((mono b.ordered e).chain r))⟩
    intro e
    exact bad ⟨U,B,_,grow_right a.ordered u,h,d,
      (split_score X M Y B).1.chain (((mono a.ordered e).chain l).sum r)⟩

-- No prescribed common refinement: divide the second menu along the
-- first tree, solve both smaller problems, then remove the inserted seam.
theorem cross_menu (l : Menu J X Y P) (r : Menu J X Y Q) (s : Rich J X Y) :
    ¬¬∃ L R, P L ∧ Q R ∧ Dom L R := by
  induction l generalizing Q with
  | leaf h f =>
    intro bad
    apply minor r s
    rintro ⟨T,Z,R,t,g,q,d⟩
    obtain ⟨L,p,e,_⟩ := f T Z t g
    exact bad ⟨L,R,p,q,e.chain d⟩
  | join a b g i j =>
    intro bad
    apply divide r a.ordered b.ordered
    rintro ⟨A,B,p,q,f⟩
    apply i p (s.left b.ordered)
    rintro ⟨L,R,l,v,h⟩
    apply j q (s.right a.ordered)
    rintro ⟨U,V,u,w,d⟩
    apply f R V v w h.hi d.hi
    rintro ⟨S,z,e⟩
    exact bad ⟨_,_,g L U l u h.lo d.lo,z,(h.sum d).chain e⟩


-- The first retagged score is no greater than the second. Rational
-- tube centres may therefore be taken at any requested positive margin.
theorem automatic (s : Supply (ordinary J X Y)) : Cross F J X Y := by
  have rich : Rich J X Y := fun _ _ p t q => Path.interior_tag s p t q
  intro k hk
  refine ⟨0,?_⟩
  intro i j _ _ L U l u bad
  apply cross_menu (menu l) (menu u) rich
  rintro ⟨R,V,⟨S,h⟩,⟨W,g⟩,d⟩
  obtain ⟨a,f⟩ := center d.lo.2 (positive i)
  obtain ⟨b,t⟩ := center d.hi.2 (positive j)
  obtain ⟨m,e⟩ := d.bound k hk
  obtain ⟨p,y⟩ := d.lo.1 (m+a)
  obtain ⟨q,z⟩ := d.hi.1 (m+b)
  exact bad ⟨R,S,V,W,p,q,h,g,f _ (lower_cutoff (Nat.le_add_left _ _) y),
    t _ (lower_cutoff (Nat.le_add_left _ _) z),
    e _ _ (lower_cutoff (Nat.le_add_right _ _) y) (lower_cutoff (Nat.le_add_right _ _) z)⟩

theorem exact_criterion :
    Ready (read F J X Y) ↔ Ready (ordinary F X Y) ∧ Ready (ordinary J X Y) :=
  ⟨fun h => converse h (automatic (supplied.mp h.1).2),
    fun h => (linear h.1 h.2).1⟩

theorem cauchy_iff (f : Supply (ordinary F X Y)) (g : Supply (ordinary J X Y)) :
    Cauchy (read F J X Y) ↔ Cauchy (ordinary F X Y) ∧ Cauchy (ordinary J X Y) := by
  constructor
  · intro c
    obtain ⟨u,v⟩ := exact_criterion.mp ⟨supplied.mpr ⟨f,g⟩,c⟩
    exact ⟨u.2,v.2⟩
  exact fun h => sum_cauchy h.1 h.2

#print axioms automatic
#print axioms exact_criterion
#print axioms cauchy_iff

#print axioms Rich.left
#print axioms Rich.right
#print axioms minor
#print axioms cross_menu
end Twin
end Spike.Stack
