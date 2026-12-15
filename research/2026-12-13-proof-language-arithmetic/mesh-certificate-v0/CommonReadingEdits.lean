import OrdinaryJointDefect
import ConservativeTags
import SignedHeightCriterion
set_option autoImplicit false
namespace CommonReadingEdits
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (ordinary Sum)
open RelationalTail (Late Cauchy Supply)
open OrdinaryFreeSeam (Integrates)
open OrdinaryJointDefect (defects)
open ConservativeTags (translate)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open CutAudit (lt)

private theorem embed {G H : Graph} (common : ∀ t, ∃ w, G t w ∧ H t w)
    {a b v : Value} {k : Int} (r : Sum H k a b v) : Sum (translate G (defects G H)) k a b v := by
  induction r with
  | leaf p q u v h =>
    obtain ⟨w, g, _⟩ := common _
    have s hval : Same (add w (add hval (neg w))) hval := by
      rw [←Spike.Stack.assoc]
      exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel w hval
    exact .leaf p q u v ⟨w, _, g, ⟨w, _, g, h, rfl⟩, (s _).symm⟩
  | join _ _ x y => exact .join x y

theorem preserve {a b : Value} {G H : Graph} (ab : lt a b) (g : Integrates G a b)
    (common : ∀ t, ∃ w, G t w ∧ H t w) (d : Integrates (defects G H) a b) :
    Integrates H a b ∧ OrdinaryCutReplacement.SameTests G H a b := by
  have z := OrdinaryJointDefect.zero_shared common
  obtain ⟨t, tests⟩ := ConservativeTags.sufficient z g (MixedCriterion.law d.2)
  have s : Supply (ordinary H a b) :=
    OrdinaryTag.supply.mpr ⟨ab, fun t p q lt' tb pt tq => by
      obtain ⟨u, w, l,r,pl,qr,_⟩ := (OrdinaryTag.supply.mp g.1).2 t p q lt' tb pt tq
      obtain ⟨z, _, hz⟩ := common u
      exact ⟨u,z,l,r,pl,qr,hz⟩⟩
  have lift {n : Nat} {v : Value} (h : Late (ordinary H a b) n v) :
      Late (ordinary (translate G (defects G H)) a b) n v :=
    let ⟨i,hi,m⟩ := h; ⟨i,hi,embed common m⟩
  have tc := MixedCriterion.law t.2
  have compare : NamedGraph.Agree (ordinary (translate G (defects G H)) a b) (ordinary H a b) := by
    constructor <;> intro k hk <;> obtain ⟨n,f⟩ := tc k hk
    · exact ⟨n, fun x y hx hy => f x y hx (lift hy)⟩
    · exact ⟨n, fun x y hx hy => f x y (lift hx) hy⟩
  have c : Cauchy (ordinary H a b) := by
    intro k hk
    obtain ⟨n,f⟩ := tc k hk
    exact ⟨n, fun x y hx hy => f x y (lift hx) (lift hy)⟩
  refine ⟨⟨s,CleanCut.cut s c⟩,?_⟩
  intro p
  have q := FixedSorted.both t.1 s compare p
  exact ⟨((tests p).1.trans q.1),((tests p).2.trans q.2)⟩

theorem exact {a b : Value} {G H : Graph} (ab : lt a b) (g : Integrates G a b)
    (common : ∀ t, ∃ w, G t w ∧ H t w) :
    Integrates H a b ↔ Integrates (defects G H) a b := by
  have z := OrdinaryJointDefect.zero_shared common
  constructor
  · intro h
    have s := OptionalReadout.anchor_supplies (OptionalReadout.ordinary_anchor ab z)
    exact ⟨s,CleanCut.cut s (OrdinaryJointDefect.defect_cauchy
      (MixedCriterion.law g.2) (MixedCriterion.law h.2))⟩
  · exact fun d => (preserve ab g common d).1

#print axioms preserve
#print axioms exact
end CommonReadingEdits
