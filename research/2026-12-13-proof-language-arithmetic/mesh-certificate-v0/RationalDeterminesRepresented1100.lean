import IntrinsicNamedAddition
set_option autoImplicit false
namespace RationalDeterminesRepresented1100
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point rat)
open RealWindow (Span readings)
open RelationalTail (Supply Lower Upper)
open NamedCompletedSeams (Exact Supplied completed)
open NamedGraph (Agree)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic

variable {a b : Value} {X Y Z : Point} {G H K : Graph}

def IntervalAgreement (G H : Graph) (a b : Value) :=
  ∀ x y, le a x → lt x y → le y b → Agree (ordinary G x y) (ordinary H x y)

theorem rational_supply (g : Integrates G a b) : Supplied a b (ordinary G) := by
  intro x y ax xy yb
  exact OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior (OrdinaryTag.supply.mp g.1).2
    ax xy yb (fun _ _ _ _ p=>p)⟩

theorem induced_exact (g : Integrates G a b) (e : IntervalAgreement G H a b) :
    Exact H a b (ordinary H) := by
  intro x y ax xy yb
  have p := e x y ax xy yb
  exact NamedGraph.trans (rational_supply g x y ax xy yb) ⟨p.2,p.1⟩ p

/-- All represented integral observations are fixed by the agreement of
    the two rational-interval theories, even when their tag graphs differ. -/
theorem represented_agreement (g : Integrates G a b) (h : Integrates H a b)
    (e : IntervalAgreement G H a b) (s : Span a b X Y) :
    Agree (readings G a b X Y) (readings H a b X Y) := by
  have hs := rational_supply h
  have ex := induced_exact g e
  have left := NamedCompletedSeams.agreement g e hs s
  have right := NamedCompletedSeams.agreement h ex hs s
  exact NamedGraph.trans (NamedCompletedSeams.supply h ex hs s) left ⟨right.2,right.1⟩

theorem cut_agreement (g : Integrates G a b) (h : Integrates H a b)
    (e : IntervalAgreement G H a b) (s : Span a b X Y) (p : Value) :
    (Lower (readings G a b X Y) p ↔ Lower (readings H a b X Y) p) ∧
    (Upper (readings G a b X Y) p ↔ Upper (readings H a b X Y) p) :=
  FixedSorted.both (RealWindow.restriction g.1 g.2 s).1
    (RealWindow.restriction h.1 h.2 s).1 (represented_agreement g h e s) p

/-- Transport a proven seam law to three independently represented graphs
    that coincide with a reference only on rational interval integrals. -/
theorem seam_from_reference {J : Graph}
    (j : Integrates J a b) (g : Integrates G a b) (h : Integrates H a b)
    (k : Integrates K a b) (eg : IntervalAgreement J G a b)
    (eh : IntervalAgreement J H a b) (ek : IntervalAgreement J K a b)
    (l : Span a b X Y) (r : Span a b Y Z)
    (p : MovingSeam.PlusCuts (readings J a b X Y) (readings J a b Y Z) (readings J a b X Z)) :
    MovingSeam.PlusCuts (readings G a b X Y) (readings H a b Y Z) (readings K a b X Z) := by
  have whole : Span a b X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  intro z
  have A := cut_agreement j g eg l
  have B := cut_agreement j h eh r
  have C := cut_agreement j k ek whole z
  constructor
  · refine C.1.symm.trans ((p z).1.trans ⟨?_,?_⟩)
    · rintro ⟨u,v,f,g',q⟩
      exact ⟨u,v,(A u).1.mp f,(B v).1.mp g',q⟩
    · rintro ⟨u,v,f,g',q⟩
      exact ⟨u,v,(A u).1.mpr f,(B v).1.mpr g',q⟩
  · refine C.2.symm.trans ((p z).2.trans ⟨?_,?_⟩)
    · rintro ⟨u,v,f,g',q⟩
      exact ⟨u,v,(A u).2.mp f,(B v).2.mp g',q⟩
    · rintro ⟨u,v,f,g',q⟩
      exact ⟨u,v,(A u).2.mpr f,(B v).2.mpr g',q⟩

/-- The rational interval theory is not just sufficient: all represented
    interval agreements restrict back exactly to that rational theory. -/
theorem equivalent (g : Integrates G a b) (h : Integrates H a b) :
    IntervalAgreement G H a b ↔
      ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  constructor
  · exact fun e _ _ z=>represented_agreement g h e z
  · intro all x y ax xy yb
    have q := IntrinsicNamedAddition.rational_span ax xy yb
    have gl := (IntrinsicNamedAddition.restrict g ax xy yb).2
    have hr := (IntrinsicNamedAddition.restrict h ax xy yb).2
    have L := NamedGraph.trans (RealWindow.restriction g.1 g.2 q).1 gl (all _ _ q)
    exact NamedGraph.trans (RealWindow.restriction h.1 h.2 q).1 L ⟨hr.2,hr.1⟩

/-- The second graph need not independently be known integrable. Its readout
    supply and agreement with one integral already imply the missing law. -/
theorem supplied_graph (g : Integrates G a b) (h : Supply (ordinary H a b))
    (e : IntervalAgreement G H a b) :
    Integrates H a b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  have u := e a b (refl _) (OrdinaryTag.supply.mp g.1).1 (refl _)
  have c := (NamedGraph.trans g.1 ⟨u.2,u.1⟩ u).1
  have i : Integrates H a b := ⟨h,CleanCut.cut h c⟩
  exact ⟨i,(equivalent g i).mp e⟩

#print axioms supplied_graph
#print axioms equivalent
#print axioms seam_from_reference
#print axioms rational_supply
#print axioms induced_exact
#print axioms represented_agreement
#print axioms cut_agreement
end RationalDeterminesRepresented1100
