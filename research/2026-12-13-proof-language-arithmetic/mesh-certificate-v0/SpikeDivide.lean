import SpikeMenu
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

-- All assertions of existence involving an undecided order end under
-- double negation. No comparison oracle for represented points.
theorem order_cases (A B : Point) (p : (¬less A B) → False)
    (q : (¬less B A) → False) : False :=
  p (fun a => q (CutHost.asymm a))

def Push (P Q H : Family → Prop) :=
  ∀ L R, P L → Q R → Ready L → Ready R →
    ¬¬∃ S, H S ∧ Dom (pair L R) S

-- A proposed split may be removed from a leaf by retaining its larger
-- child ordinate as a legal tag for the original cell.
theorem crush (l : less X M) (r : less M Y)
    (d : ∀ T Z, Tagged X T Y → J T Z → ∃ R, H R ∧ Dom R (score X Y Z) ∧ Dom (score X Y Z) R) :
    Push (Single J X M) (Single J M Y) H := by
  rintro _ _ ⟨T,A,t,f,rfl⟩ ⟨U,B,u,g,rfl⟩ _ _ bad
  apply order_cases A B
  · intro h
    obtain ⟨R,v,_,b⟩ := d T A (grow_left t r) f
    have p := (stay (RealGrid.weight X M A)).sum (mono r h)
    exact bad ⟨R,v,p.chain ((split_score X M Y A).2.chain b)⟩
  intro h
  obtain ⟨R,v,_,b⟩ := d U B (grow_right l u) g
  have p := (mono l h).sum (stay (RealGrid.weight M Y B))
  exact bad ⟨R,v,p.chain ((split_score X M Y B).2.chain b)⟩

theorem divide (s : Menu J X Y H) (l : less X M) (r : less M Y) :
    ¬¬∃ P Q, Menu J X M P ∧ Menu J M Y Q ∧ Push P Q H := by
  induction s with
  | leaf o d =>
    exact fun bad => bad ⟨_,_,single J l,single J r,crush l r d⟩
  | @join X Z Y P Q H a b g i j =>
    intro bad
    have left : ¬less M Z := by
      intro h
      apply i l h
      rintro ⟨P₁,P₂,u,v,f⟩
      apply bad
      refine ⟨_,_,u,union_menu v b,?_⟩
      rintro L _ t ⟨R,S,c,d,m,n,rfl⟩ w _ stop
      apply f L R t c w m
      rintro ⟨U,e,k⟩
      exact stop ⟨_,g _ _ e d k.hi n,
        (rotate_sum w m n).2.chain (k.sum (stay n))⟩
    have right : ¬less Z M := by
      intro h
      apply j h r
      rintro ⟨Q₁,Q₂,u,v,f⟩
      apply bad
      refine ⟨_,_,union_menu a u,v,?_⟩
      rintro _ S ⟨L,R,c,d,m,n,rfl⟩ t _ w stop
      apply f R S d t n w
      rintro ⟨U,e,k⟩
      exact stop ⟨_,g _ _ c e m k.hi,
        (rotate_sum m n w).1.chain ((stay m).sum k)⟩
    -- Coincidence of the cuts: reuse the two old children, transporting
    -- only the presentation of their common endpoint. No zero-width leaf.
    have eq := CutHost.tight right left
    apply bad
    refine ⟨P,Q,a.move (identity _) eq,b.move eq (identity _),?_⟩
    exact fun L R p q u v stop => stop ⟨_,g L R p q u v,stay (plus_ready u v)⟩

#print axioms order_cases
#print axioms crush
#print axioms divide
end Twin
end Spike.Stack
