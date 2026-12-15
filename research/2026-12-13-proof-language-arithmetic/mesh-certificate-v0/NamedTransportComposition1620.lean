import NamedMonotoneTransport1615
set_option autoImplicit false
namespace NamedTransportComposition
open ModulusZone (Value)
open CutHost (Point)
open RealGrid (guess)
open WindowSlope (le)
open CutAudit (lt)
open NamedMonotoneTransport (FollowsOn)
open RationalDensity (Graph)
open RealWindow (Span readings)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)
variable {a b c d p q : Value} {X Y U V W Z : Point} {A B C : Graph}

theorem follows_comp (f g : Value→Value)
    (h : FollowsOn a b f X U) (k : FollowsOn c d g U W)
    (bounds : ∀ x,le a x → le x b → le c (f x) ∧ le (f x) d) :
    FollowsOn a b (fun x=>g (f x)) X W := by
  intro n
  obtain ⟨j,K⟩ := k n
  obtain ⟨i,H⟩ := h j
  exact ⟨i,fun x t l u=>K (f x) (H x t l u) (bounds x l u).1 (bounds x l u).2⟩

def Maps (a b c d : Value) (f : Value→Value) :=
  ∀ x y,le a x → lt x y → le y b → le c (f x) ∧ lt (f x) (f y) ∧ le (f y) d

theorem closed_bounds {f : Value→Value} (h : Maps a b c d f) (ab : lt a b)
    (congr : ∀ x y,AdjacentSplice.Same x y → AdjacentSplice.Same (f x) (f y))
    (x : Value) (ax : le a x) (xb : le x b) : le c (f x) ∧ le (f x) d := by
  open SignedOrderCore in
  have baseline := h a b (refl _) ab (refl _)
  constructor
  · by_cases u : x.v*b.d<b.v*x.d
    · exact (h x b ax u (SignedOrderCore.refl _)).1
    · have q := congr x b (SignedOrderCore.anti xb (SignedOrderCore.order u))
      exact GaugeReplay.carryLe rfl q.symm (Spike.Stack.transV baseline.1 (SignedOrderCore.weak baseline.2.1))
  · by_cases u : a.v*x.d<x.v*a.d
    · exact (h a x (SignedOrderCore.refl _) u xb).2.2
    · have q := congr a x (SignedOrderCore.anti ax (SignedOrderCore.order u))
      exact GaugeReplay.carryLe q rfl (Spike.Stack.transV (SignedOrderCore.weak baseline.2.1) baseline.2.2)

#print axioms closed_bounds

theorem maps_comp {f g : Value→Value} (h : Maps a b c d f) (k : Maps c d p q g) :
    Maps a b p q (fun x=>g (f x)) := by
  intro x y l e u
  obtain ⟨l',e',u'⟩ := h x y l e u
  exact k (f x) (f y) l' e' u'

def Matches (A B : Graph) (a b : Value) (f : Value→Value) :=
  ∀ x y,le a x → lt x y → le y b → Agree (ordinary A x y) (ordinary B (f x) (f y))

theorem matches_comp {f g : Value→Value} (h : Maps a b c d f)
    (bI : Integrates B c d) (e : Matches A B a b f) (v : Matches B C c d g) :
    Matches A C a b (fun x=>g (f x)) := by
  intro x y l t u
  obtain ⟨L,T,U⟩ := h x y l t u
  have s := (IntrinsicNamedAddition.restrict bI L T U).1.1
  exact NamedGraph.trans s (e x y l t u) (v (f x) (f y) L T U)

theorem composed_readings (f g : Value→Value) (aI : Integrates A a b)
    (bI : Integrates B c d) (cI : Integrates C p q)
    (s : Span a b X Y) (t : Span p q W Z)
    (hfX : FollowsOn a b f X U) (hgU : FollowsOn c d g U W)
    (hfY : FollowsOn a b f Y V) (hgV : FollowsOn c d g V Z)
    (bounds : ∀ x,le a x → le x b → le c (f x) ∧ le (f x) d)
    (mf : Maps a b c d f) (mg : Maps c d p q g)
    (cf : Matches A B a b f) (cg : Matches B C c d g) :
    Agree (readings A a b X Y) (readings C p q W Z) :=
  NamedMonotoneTransport.exact (fun x=>g (f x)) aI cI s t
    (follows_comp f g hfX hgU bounds) (follows_comp f g hfY hgV bounds)
    (maps_comp mf mg) (matches_comp mf bI cf cg)

theorem derived_bounds (f g : Value→Value) (aI : Integrates A a b)
    (bI : Integrates B c d) (cI : Integrates C p q)
    (s : Span a b X Y) (t : Span p q W Z)
    (hfX : FollowsOn a b f X U) (hgU : FollowsOn c d g U W)
    (hfY : FollowsOn a b f Y V) (hgV : FollowsOn c d g V Z)
    (alias : ∀ x y,AdjacentSplice.Same x y → AdjacentSplice.Same (f x) (f y))
    (mf : Maps a b c d f) (mg : Maps c d p q g)
    (cf : Matches A B a b f) (cg : Matches B C c d g) :
    Agree (readings A a b X Y) (readings C p q W Z) :=
  composed_readings f g aI bI cI s t hfX hgU hfY hgV
    (closed_bounds mf (OrdinaryTag.supply.mp aI.1).1 alias) mf mg cf cg

#print axioms derived_bounds

#print axioms follows_comp
#print axioms maps_comp
#print axioms matches_comp
#print axioms composed_readings
end NamedTransportComposition
