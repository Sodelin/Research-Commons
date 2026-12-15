import ExactReadoutRelation0955
set_option autoImplicit false
namespace RelationalSeamReadout1000
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open ExactReadoutRelation0955 (Check)
open FreeSeam (glue)
open NamedGraph (Agree constant)
open RelationalTail (Supply Cauchy Lower Upper Sep)
open SignedOrderCore PairArithmetic
open EndpointMotion (add)
open AdjacentSplice (Same)
variable {G H : Graph} {a b c u v w : Value}

private theorem constant_supply (p : Value) : Supply (constant p) :=
  fun i=>⟨p,i,Nat.le_refl _,rfl⟩

private theorem no_self {j : Int} (hj : 0<j) (x : Value) : ¬Sep j x x :=
  fun h=>noLt (refl _) (RelationalTail.pos hj h)

private theorem constant_cauchy (p : Value) : Cauchy (constant p) := by
  intro j hj
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
  exact no_self hj _

private theorem constant_pair (u v : Value) :
    Agree (PiecewiseMesh.pair (constant u) (constant v)) (constant (add u v)) := by
  constructor <;> intro j hj <;> refine ⟨0,?_⟩
  · rintro _ _ ⟨_,_,_,_,⟨_,_,rfl⟩,⟨_,_,rfl⟩,rfl⟩ ⟨_,_,rfl⟩
    exact no_self hj _
  · rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,_,_,⟨_,_,rfl⟩,⟨_,_,rfl⟩,rfl⟩
    exact no_self hj _

/-- Composition takes two verified readouts, not an antiderivative or a
    function selecting one readout for every interval. -/
theorem splice (ab : lt a b) (bc : lt b c) (g : Integrates G a b) (h : Integrates H b c)
    (l : Check G a b u) (r : Check H b c v) :
    Check (glue b G H) a c (add u v) := by
  have whole := (OrdinaryFreeSeam.criterion ab bc).mpr ⟨g,h⟩
  have s := PiecewiseMesh.supply.mpr ⟨constant_supply u,constant_supply v⟩
  have near := PiecewiseMesh.close (constant_cauchy u) (constant_cauchy v)
  have plus := PiecewiseMesh.addition s near
  have e := FixedSorted.both s (constant_supply (add u v)) (constant_pair u v)
  apply (RelationalTail.same_iff whole.1 (constant_supply (add u v))
    (MixedCriterion.law whole.2) (constant_cauchy (add u v))).mpr
  intro p
  apply ((OrdinaryFreeSeam.exact ab bc g h p).1.trans ?_).trans
    ((plus p).1.symm.trans (e p).1)
  constructor
  · rintro ⟨x,y,lx,ry,hxy⟩
    exact ⟨x,y,(FixedSorted.both g.1 (constant_supply u) l x).1.mp lx,
      (FixedSorted.both h.1 (constant_supply v) r y).1.mp ry,hxy⟩
  · rintro ⟨x,y,lx,ry,hxy⟩
    exact ⟨x,y,(FixedSorted.both g.1 (constant_supply u) l x).1.mpr lx,
      (FixedSorted.both h.1 (constant_supply v) r y).1.mpr ry,hxy⟩

theorem splice_iff (ab : lt a b) (bc : lt b c) (g : Integrates G a b) (h : Integrates H b c)
    (l : Check G a b u) (r : Check H b c v) :
    Check (glue b G H) a c w ↔ Same (add u v) w := by
  have total := splice ab bc g h l r
  exact ⟨fun q=>ExactReadoutRelation0955.unique ((OrdinaryFreeSeam.criterion ab bc).mpr ⟨g,h⟩).1 total q,
    fun e=>ExactReadoutRelation0955.recode e total⟩

/-- A tree stores local exact readouts and checks each supplied merge
    against them. No global primitive, ordered sampler, or choice of local
    readout function appears in the evidence. -/
inductive Receipt : Graph → Value → Value → Value → Prop
  | leaf {G : Graph} {a b u : Value} :
      Supply (ordinary G a b) → Check G a b u → Receipt G a b u
  | join {G H : Graph} {a b c u v w : Value} :
      Receipt G a b u → Receipt H b c v → Same (add u v) w →
      Receipt (glue b G H) a c w

theorem receipt_sound (r : Receipt G a b w) : Integrates G a b ∧ Check G a b w := by
  induction r with
  | @leaf K x y u s h =>
    have near := (NamedGraph.trans (constant_supply u) h ⟨h.2,h.1⟩).1
    exact ⟨⟨s,CleanCut.cut s near⟩,h⟩
  | join _ _ s L R =>
    have ab := (OrdinaryTag.supply.mp L.1.1).1
    have bc := (OrdinaryTag.supply.mp R.1.1).1
    exact ⟨(OrdinaryFreeSeam.criterion ab bc).mpr ⟨L.1,R.1⟩,
      (splice_iff ab bc L.1 R.1 L.2 R.2).mpr s⟩

theorem receipt_unique (l : Receipt G a b u) (r : Receipt G a b v) : Same u v :=
  ExactReadoutRelation0955.unique (receipt_sound l).1.1 (receipt_sound l).2 (receipt_sound r).2

/-- Existence of some readout per leaf suffices for arbitrary finite plans.
    The witnesses are unpacked only inside the proof, without a choice axiom. -/
theorem receipt_exists (plan : PiecewiseMesh.Plan a b)
    (h : PiecewiseMesh.Each (fun K x y => Supply (ordinary K x y) ∧ ∃ r, Check K x y r) plan) :
    ∃ z, Receipt (FreeReflection.graph plan) a b z := by
  induction plan with
  | leaf K _ =>
    obtain ⟨g,z,r⟩ := h
    exact ⟨z,.leaf g r⟩
  | join L R lh rh =>
    obtain ⟨u,l⟩ := lh h.1
    obtain ⟨v,r⟩ := rh h.2
    exact ⟨add u v,.join l r rfl⟩

#print axioms receipt_exists
#print axioms receipt_sound
#print axioms receipt_unique
#print axioms splice
#print axioms splice_iff
end RelationalSeamReadout1000
