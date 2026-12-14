import SpikeInvariant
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

-- Pairing two arbitrary source sets requires no equality test on either.
def union {D : Type} (c : I → D) (f : O → D) : I ⊕ O → D
  | .inl i => c i
  | .inr o => f o

theorem separate {R : I ⊕ O → Prop} (p : Packet (union c f) R z) :
    ∃ P Q x y, Packet c P x ∧ Packet f Q y ∧ z = add x y ∧
      (∀ i, P i → R (.inl i)) ∧ (∀ o, Q o → R (.inr o)) := by
  induction p with
  | empty => exact ⟨_,_,_,_,.empty,.empty,(ze _).symm,fun _ h => h,fun _ h => h⟩
  | sing i =>
    cases i with
    | inl i => exact ⟨_,_,_,_,.sing i,.empty,by rw [symV,ze]; rfl,
        fun _ h => congrArg Sum.inl h,fun _ h => False.elim h⟩
    | inr o => exact ⟨_,_,_,_,.empty,.sing o,(ze _).symm,
        fun _ h => False.elim h,fun _ h => congrArg Sum.inr h⟩
  | pair _ _ h u v =>
    obtain ⟨_,_,_,_,p,q,rfl,l,r⟩ := u
    obtain ⟨_,_,_,_,s,t,rfl,g,m⟩ := v
    exact ⟨_,_,_,_,.pair p s (fun _ x y => h _ (l _ x) (g _ y)),
      .pair q t (fun _ x y => h _ (r _ x) (m _ y)),exchange _ _ _ _,
      fun _ e => e.elim (fun a => .inl (l _ a)) (fun a => .inr (g _ a)),
      fun _ e => e.elim (fun a => .inl (r _ a)) (fun a => .inr (m _ a))⟩

theorem union_bound (h : Bounded c d) (g : Bounded f e) :
    Bounded (union c f) (add d e) := by
  intro _ _ t
  obtain ⟨_,_,_,_,p,q,rfl,_⟩ := separate t
  exact both (h _ _ p) (g _ _ q)

theorem inject {P : I → Prop} (p : Packet c P x) (j : I → O)
    (m : ∀ i i', j i = j i' → i = i') (h : ∀ i, f (j i) = c i) :
    ∃ Q, Packet f Q x ∧ ∀ o, Q o → ∃ i, P i ∧ j i=o := by
  induction p with
  | empty => exact ⟨_,.empty,fun _ h => False.elim h⟩
  | sing i =>
    rw [←h i]
    exact ⟨_,.sing _,fun _ v => ⟨i,rfl,v.symm⟩⟩
  | pair _ _ d u v =>
    obtain ⟨_,a,g⟩ := u
    obtain ⟨_,b,k⟩ := v
    refine ⟨_,.pair a b ?_,?_⟩
    · intro _ x y
      obtain ⟨i,p,e⟩ := g _ x
      obtain ⟨l,q,r⟩ := k _ y
      cases m i l (e.trans r.symm)
      exact d _ p q
    intro o t
    rcases t with x|y
    · obtain ⟨i,p,e⟩ := g _ x
      exact ⟨i,.inl p,e⟩
    obtain ⟨l,q,r⟩ := k _ y
    exact ⟨l,.inr q,r⟩

theorem merge_packets {P : I → Prop} {Q : O → Prop} {a : I → Point} {b : O → Point}
    (p : Packet c P x) (q : Packet f Q y)
    (l : ∀ i, P i → CutHost.Same T (a i)) (r : ∀ o, Q o → CutHost.Same T (b o)) :
    ∃ R, Packet (union c f) R (add x y) ∧ ∀ i, R i → CutHost.Same T (union a b i) := by
  obtain ⟨_,d,h⟩ := inject (f:=union c f) p Sum.inl (fun _ _ => Sum.inl.inj) (fun _ => rfl)
  obtain ⟨_,e,g⟩ := inject (f:=union c f) q Sum.inr (fun _ _ => Sum.inr.inj) (fun _ => rfl)
  refine ⟨_,.pair d e ?_,?_⟩
  · intro _ u v
    obtain ⟨_,_,rfl⟩ := h _ u
    obtain ⟨_,_,bad⟩ := g _ v
    cases bad
  intro _ t
  rcases t with u|v
  · obtain ⟨i,m,rfl⟩ := h _ u
    exact l _ m
  obtain ⟨o,m,rfl⟩ := g _ v
  exact r _ m

#print axioms separate
#print axioms union_bound
#print axioms inject
#print axioms merge_packets
end Spike.Stack
