import OrdinarySqueeze
set_option autoImplicit false
namespace OrdinaryFreeSeam
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open FreeSeam (glue)
open FreePlan (Regular)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply Cauchy Lower Upper)
open MovingSeam (PlusCuts)
open CutShape (IsCut)
open OrdinaryTag (ordinary)
open MixedMesh (base)
variable {a b c : Value} {G H : Graph}

def Integrates (K : Graph) (x y : Value) :=
  Supply (ordinary K x y) ∧ IsCut (ordinary K x y)

theorem criterion (ab : lt a b) (bc : lt b c) :
    Integrates (glue b G H) a c ↔ Integrates G a b ∧ Integrates H b c := by
  have ac : lt a c := by
    have i := ltScale c.pos ab
    have j := scale a.pos (weak bc)
    apply ltUnscale b.pos
    simp only [slide,timesComm,switch] at i j ⊢
    exact tri i j
  have convert {K : Graph} {x y : Value} (xy : lt x y) :
      Integrates K x y ↔ Regular K x y :=
    ⟨fun h => FixedBox.by_cut.mpr ⟨xy,(OrdinarySqueeze.criterion xy).mp h⟩,
      fun h => (OrdinarySqueeze.criterion xy).mpr (FixedBox.by_cut.mp h).2⟩
  exact (convert ac).trans ((FreeReflection.criterion ab bc).trans (and_congr (convert ab).symm (convert bc).symm))

theorem exact (ab : lt a b) (bc : lt b c)
    (g : Integrates G a b) (h : Integrates H b c) :
    PlusCuts (ordinary G a b) (ordinary H b c) (ordinary (glue b G H) a c) := by
  have l := FixedBox.by_cut.mpr ⟨ab,(OrdinarySqueeze.criterion ab).mp g⟩
  have r := FixedBox.by_cut.mpr ⟨bc,(OrdinarySqueeze.criterion bc).mp h⟩
  have j := (FreePlan.join l r).2
  have w := (criterion ab bc).mpr ⟨g,h⟩
  intro p
  have E := OrdinarySqueeze.agreement w.1 w.2 p
  constructor
  · constructor
    · intro x
      obtain ⟨q,r,l,r',e⟩ := (j p).1.mp (E.1.mp x)
      exact ⟨q,r,(OrdinarySqueeze.agreement g.1 g.2 q).1.mpr l,
        (OrdinarySqueeze.agreement h.1 h.2 r).1.mpr r',e⟩
    · rintro ⟨q,r,l,r',e⟩
      exact E.1.mpr ((j p).1.mpr ⟨q,r,(OrdinarySqueeze.agreement g.1 g.2 q).1.mp l,
        (OrdinarySqueeze.agreement h.1 h.2 r).1.mp r',e⟩)
  constructor
  · intro x
    obtain ⟨q,r,l,r',e⟩ := (j p).2.mp (E.2.mp x)
    exact ⟨q,r,(OrdinarySqueeze.agreement g.1 g.2 q).2.mpr l,
      (OrdinarySqueeze.agreement h.1 h.2 r).2.mpr r',e⟩
  · rintro ⟨q,r,l,r',e⟩
    exact E.2.mpr ((j p).2.mpr ⟨q,r,(OrdinarySqueeze.agreement g.1 g.2 q).2.mp l,
      (OrdinarySqueeze.agreement h.1 h.2 r).2.mp r',e⟩)

theorem finite (P : PiecewiseMesh.Plan a c) (h : FreeReflection.Strict P) :
    Integrates (FreeReflection.graph P) a c ↔ PiecewiseMesh.Each Integrates P := by
  induction P with
  | leaf _ _ => exact Iff.rfl
  | join P Q l r =>
    exact (criterion (FreeReflection.ordered P h.1) (FreeReflection.ordered Q h.2)).trans
      (and_congr (l h.1) (r h.2))

theorem finite_exact (P : PiecewiseMesh.Plan a c) (h : FreeReflection.Strict P)
    (e : PiecewiseMesh.Each Integrates P) :
    Supply (PiecewiseMesh.raw P) ∧ Cauchy (PiecewiseMesh.raw P) ∧
      ∀ p, (Lower (ordinary (FreeReflection.graph P) a c) p ↔ Lower (PiecewiseMesh.raw P) p) ∧
        (Upper (ordinary (FreeReflection.graph P) a c) p ↔ Upper (PiecewiseMesh.raw P) p) := by
  induction P with
  | leaf K _ =>
    exact ⟨OrdinarySqueeze.promote e.1,
      OrdinarySqueeze.near_cauchy e.1 (MixedCriterion.law e.2),
      OrdinarySqueeze.agreement e.1 e.2⟩
  | join P Q ihP ihQ =>
    obtain ⟨sp,cp,p⟩ := ihP h.1 e.1
    obtain ⟨sq,cq,q⟩ := ihQ h.2 e.2
    have u := PiecewiseMesh.supply.mpr ⟨sp,sq⟩
    have v := PiecewiseMesh.close cp cq
    have b := PiecewiseMesh.addition u v
    have o := exact (FreeReflection.ordered P h.1) (FreeReflection.ordered Q h.2)
      ((finite P h.1).mpr e.1) ((finite Q h.2).mpr e.2)
    refine ⟨u,v,fun z => ⟨?_,?_⟩⟩
    · apply (o z).1.trans
      apply Iff.trans _ (b z).1.symm
      constructor
      · rintro ⟨x,y,A,B,C⟩
        exact ⟨x,y,(p x).1.mp A,(q y).1.mp B,C⟩
      · rintro ⟨x,y,A,B,C⟩
        exact ⟨x,y,(p x).1.mpr A,(q y).1.mpr B,C⟩
    · apply (o z).2.trans
      apply Iff.trans _ (b z).2.symm
      constructor
      · rintro ⟨x,y,A,B,C⟩
        exact ⟨x,y,(p x).2.mp A,(q y).2.mp B,C⟩
      · rintro ⟨x,y,A,B,C⟩
        exact ⟨x,y,(p x).2.mpr A,(q y).2.mpr B,C⟩

#print axioms finite_exact
#print axioms finite
#print axioms criterion
#print axioms exact
end OrdinaryFreeSeam
