import SpikePad
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

theorem Under.trans {R : Value → Prop} (u : Under P Q) (v : Under Q R) : Under P R := by
  intro d h
  obtain ⟨b,j,k⟩ := v d h
  obtain ⟨a,p,l⟩ := u _ j
  exact ⟨a,p,transV l k⟩

theorem Rich.inside (s : Rich F X Y) (l : ¬less A X) (r : ¬less Y B) :
    Rich F A B := fun _ _ p g q => s _ _ (passU l p) g (passL r q)

theorem Tariff.include {m n : Nat} (h : Tariff J (stage m) X Y P)
    (j : ∀ T Z, J T Z → F T Z) (v : n≤m) : Tariff F (stage n) X Y P := by
  induction h with
  | leaf o f t a u b w =>
    obtain ⟨p,q,l,r,d⟩ := f
    exact .leaf o ⟨p,q,l,r,fun e => d (tri e
      (rightScale ((gap _ _).mp (RelationalTail.pos (positive n) e)) (TubeFTC.stageLe v)))⟩
      t (j _ _ a) u (j _ _ b) w
  | join _ _ l r => exact .join l r

-- A nonempty finite collection of selected positive intervals. Arithmetic
-- stages and subgraphs may differ at every leaf. At a gap we require only
-- weak order; no indication whether two consecutive endpoints coincide.
inductive Selection (F : Data) (n : Nat) :
    Point → Point → (Value → Prop) → Prop where
  | one {A B P m J} : n≤m → (∀ T Z, J T Z → F T Z) →
      Tariff J (stage m) A B P → Selection F n A B P
  | more {A B C D P Q} : Selection F n A B P → Selection F n C D Q →
      (¬ less C B) → Selection F n A D (combine_fees P Q)

theorem Selection.ordered (p : Selection F n A B P) : less A B := by
  induction p with
  | one _ _ h => exact h.ordered
  | @more A B C D P Q _ _ w l r =>
    exact CutHost.trans ((CutHost.cotrans l C).resolve_right w) r

theorem Selection.pack (p : Selection F n A B P) (s : Rich F A B) :
    ∃ Q, Tariff F (stage n) A B Q ∧ Under P Q := by
  induction p with
  | one v j h => exact ⟨_,h.include j v,self_under _⟩
  | @more A B C D P Q u v w l r =>
    have ab := u.ordered
    have cd := v.ordered
    obtain ⟨_,a,b⟩ := l (s.left ((CutHost.cotrans cd B).resolve_left w))
    obtain ⟨_,c,d⟩ := r (s.right ((CutHost.cotrans ab C).resolve_right w))
    obtain ⟨_,e,g⟩ := a.extend_right w (((s.right ab).left cd).padding n)
    exact ⟨_,.join e c,(b.trans g).join d⟩

theorem Selection.extend (p : Selection F n A B P)
    (s : Rich F X Y) (l : ¬less A X) (r : ¬less Y B) :
    ∃ Q, Tariff F (stage n) X Y Q ∧ Under P Q := by
  have ab := p.ordered
  have ay := (CutHost.cotrans ab Y).resolve_right r
  have xb := (CutHost.cotrans ab X).resolve_left l
  obtain ⟨_,a,b⟩ := p.pack (s.inside l r)
  obtain ⟨_,c,d⟩ := a.extend_left l ((s.left ay).padding n)
  obtain ⟨_,e,g⟩ := c.extend_right r ((s.right xb).padding n)
  exact ⟨_,e,(b.trans d).trans g⟩

-- One single budget, not one budget per selected interval.
theorem Cheap.select {hk : 0<k} (h : Cheap F X Y hk n)
    (s : Rich F X Y) (l : ¬less A X) (r : ¬less Y B) (p : Selection F n A B P) :
    ∃ d, P d ∧ lt d (GaugeLedger.unit hk) := by
  obtain ⟨_,v,g⟩ := p.extend s l r
  obtain ⟨_,b,q⟩ := h _ v
  obtain ⟨_,a,c⟩ := g _ b
  exact ⟨_,a,TubePatch.larger c q⟩

theorem Cheap.restrict {hk : 0<k} (h : Cheap F X Y hk n)
    (s : Rich F X Y) (l : ¬less A X) (r : ¬less Y B)
    (j : ∀ T Z, J T Z → F T Z) (v : n≤m) : Cheap J A B hk m :=
  fun _ p => h.select s l r (.one v j p)

theorem select_criterion :
    Ready (ordinary F X Y) ↔ less X Y ∧ Rich F X Y ∧
      ∀ k : Int, ∀ hk : 0<k, ∃ n, ∀ A B P, (¬less A X) → (¬less Y B) →
        Selection F n A B P → ∃ d, P d ∧ lt d (GaugeLedger.unit hk) := by
  constructor
  · intro w
    obtain ⟨o,s,t⟩ := finite_test.mp w
    refine ⟨o,s,?_⟩
    intro k hk
    obtain ⟨n,h⟩ := t k hk
    exact ⟨n,fun _ _ _ => h.select s⟩
  rintro ⟨o,s,t⟩
  refine finite_test.mpr ⟨o,s,?_⟩
  intro k hk
  obtain ⟨n,h⟩ := t k hk
  exact ⟨n,fun _ v => h X Y _ (fun u => CutHost.asymm u u)
    (fun u => CutHost.asymm u u) (.one (Nat.le_refl _) (fun _ _ a => a) v)⟩

#print axioms Under.trans
#print axioms Rich.inside
#print axioms Tariff.include
#print axioms Selection.ordered
#print axioms Selection.pack
#print axioms Selection.extend
#print axioms Cheap.select
#print axioms Cheap.restrict
#print axioms select_criterion
end Spike.Stack.Twin
