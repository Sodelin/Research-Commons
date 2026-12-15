import SignedQuotientDirected1835
set_option autoImplicit false
namespace SparseQuotientDirected
open ModulusZone (Value)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open IntrinsicDirectedAnchor (intrinsic)
open PrimitiveIncrement (difference)
open RationalCancellationTransfer (image RationalExact)
open NormalizedSeamQuotients (Unaligned)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore (weak refl)
open Spike.Stack (transV)
open RationalDensity (Graph Dense)
open OrdinaryTag (Sum ordinary)
open RelationalTail (Late Supply Cauchy)
open CompletedPacket (increment)
variable {a b x y : Value} {v : Value} {H G : Graph} {X Y : Point} {P : Value → Value}

private theorem map {k : Int} (m : ∀ t w, le x t → le t y → H t w → G t w)
    (s : Sum H k x y v) : Sum G k x y v := by
  induction s with
  | leaf h e l r t => exact .leaf h e l r (m _ _ l r t)
  | join l r L R =>
    exact .join (L (fun t w xt tz z=>m t w xt (transV tz (weak (OrdinaryTag.positive_span r))) z))
      (R (fun t w zt ty z=>m t w (transV (weak (OrdinaryTag.positive_span l)) zt) ty z))

theorem exact_thin
    (m : ∀ t w, le a t → le t b → H t w → G t w)
    (E : RationalExact G a b (increment P)) : RationalExact H a b (increment P) := by
  intro x y ax xy yb
  have lift {n : Nat} {z : Value} (h : Late (ordinary H x y) n z) :
      Late (ordinary G x y) n z := by
    obtain ⟨j,nj,h⟩ := h
    exact ⟨j,nj,map (fun t w xt ty => m t w (transV ax xt) (transV ty yb)) h⟩
  have e := E x y ax xy yb
  constructor
  · intro k kp; obtain ⟨n,R⟩ := e.1 k kp
    exact ⟨n,fun _ _ M N=>R _ _ (lift M) N⟩
  · intro k kp; obtain ⟨n,R⟩ := e.2 k kp
    exact ⟨n,fun _ _ M N=>R _ _ M (lift N)⟩

/-- Arbitrary dense subsets of the legal tags of a checked finite
    piecewise quotient inherit its directed FTC, without a chosen sampler. -/
theorem sparse_tree (T : Unaligned P G a b) (d : Dense H a b)
    (m : ∀ t w, le a t → le t b → H t w → G t w)
    (x : Inside a b X) (y : Inside a b Y) :
    Integrates H a b ∧ Agree (intrinsic H x y)
      (difference (image P a b Y) (image P a b X)) := by
  obtain ⟨g,E⟩ := NormalizedSeamQuotients.exact T
  have ab := (OrdinaryTag.supply.mp g.1).1
  have e := exact_thin m E
  have s : Supply (ordinary H a b) := OrdinaryTag.supply.mpr ⟨ab,d⟩
  have z := e a b (refl _) ab (refl _)
  have ks : Supply (constant (increment P a b)) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  have zg := E a b (refl _) ab (refl _)
  have A : Agree (ordinary H a b) (ordinary G a b) :=
    NamedGraph.trans ks z ⟨zg.2,zg.1⟩
  have C (p : Value) := FixedSorted.both s g.1 A p
  have L (p : Value) := (C p).1
  have U (p : Value) := (C p).2
  have K := g.2
  have c : CutShape.IsCut (ordinary H a b) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨p,q⟩ := K.inhabited_lower; exact ⟨p,(L p).mpr q⟩
    · obtain ⟨p,q⟩ := K.inhabited_upper; exact ⟨p,(U p).mpr q⟩
    · exact fun p q pq e=>(L p).mpr (K.closed_lower p q pq ((L q).mp e))
    · exact fun p q pq e=>(U q).mpr (K.closed_upper p q pq ((U p).mp e))
    · intro p e; obtain ⟨q,pq,Q⟩ := K.rounded_lower p ((L p).mp e)
      exact ⟨q,pq,(L q).mpr Q⟩
    · intro p e; obtain ⟨q,qp,Q⟩ := K.rounded_upper p ((U p).mp e)
      exact ⟨q,qp,(U q).mpr Q⟩
    · exact fun p q ep eq=>K.separated p q ((L p).mp ep) ((U q).mp eq)
    · intro p q pq
      rcases K.located p q pq with e|e
      · exact .inl ((L p).mpr e)
      · exact .inr ((U q).mpr e)
  have h : Integrates H a b := ⟨s,c⟩
  exact ⟨h,ChartFreeDirectedFTC.order_free h ab e x y⟩

#print axioms exact_thin
#print axioms sparse_tree
end SparseQuotientDirected
