import SpikeLevels
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}



open TubeDivision (WeakRun WeakDivisions Gauge)
open TubePatch (smaller larger)
variable {R : Gauge}



variable {I : Type} {F J : Data} {tag : I → Point} {cost : I → Value}
  {l₀ r₀ l₁ r₁ : Bool} {a₀ a₁ : Bool → Value} {U₀ U₁ : Bool → I → Prop}
  {H₀ H₁ : I → Prop} {d e : Value}


variable {G' : Link}

open RationalProgram.Fixed (optimal interior index select selected)

open RelationalTail (Below)
open NamedGraph (constant)

theorem one_side (s : Cauchy S) (v : Cauchy V)
    (t : ∀ n j, 0<j → ∃ x y, Late S n x ∧ Late V n y ∧ ¬Sep j (add y d) x) :
    Below S (pair V (constant d)) := by
  have z : Cauchy (constant d) := by
    intro k hk
    refine ⟨0,?_⟩
    rintro x y ⟨_,_,a⟩ ⟨_,_,b⟩
    change x=d at a
    change y=d at b
    subst x;subst y
    exact fun e => noLt (refl _) (RelationalTail.pos hk e)
  intro k hk
  have l := mulPos (positive 1) hk
  have r := mulPos (positive 1) l
  obtain ⟨i,f⟩ := s _ l
  obtain ⟨o,g⟩ := PiecewiseMesh.close v z _ r
  obtain ⟨x,y,a,b,u⟩ := t (i+o) _ r
  refine ⟨i+o,?_⟩
  intro p q hp hq bad
  have c := Nat.le_add_right i o
  have e := Nat.le_add_left o i
  have m := (RelationalTail.split bad x).resolve_right
    (f _ _ (lower_cutoff c hp) (lower_cutoff c a))
  exact (RelationalTail.split m (add y d)).elim
    (g _ _ (assemble (lower_cutoff e b) ⟨o,Nat.le_refl _,rfl⟩) (lower_cutoff e hq)) u

theorem exact_cap (hk : 0<k) (nonneg : ∀ i, 0≤(cost i).v)
    (b : Bounded cost e) (d : ∀ j, ∀ hj : 0<j, Claim G' tag cost hj)
    (h : Overlay F J G' k X Y S V) :
    Below S (pair V (constant (fee (coin (add e e)) (add e e).v hk))) ∧
    Below V (pair S (constant (fee (coin (add e e)) (add e e).v hk))) := by
  obtain ⟨a,l⟩ := X.left
  obtain ⟨r,u⟩ := Y.right
  obtain ⟨p,g,o⟩ := ordered (meshes h).1
  have ab := smaller (CutAudit.separated X.core l g) (weak (CutAudit.separated Y.core o u))
  have s := (ready (meshes h).1).2
  have v := (ready (meshes h).2).2
  refine ⟨one_side s v ?_,one_side v s ?_⟩
  all_goals
    intro n j hj
    obtain ⟨i,f⟩ := estimate hk (positive (index a r j)) nonneg b (d _ _) h n
    obtain ⟨z,L⟩ := RealGrid.left l
    obtain ⟨w,R⟩ := RealGrid.right u
    obtain ⟨x,hx⟩ := RealGrid.supply X (z+i)
    obtain ⟨y,hy⟩ := RealGrid.supply Y (w+i)
    obtain ⟨t,q,c,m,aa,bb⟩ := f x y (lower_cutoff (Nat.le_add_left _ _) hx)
      (lower_cutoff (Nat.le_add_left _ _) hy)
    have hi := interior hj (weak (L _ (lower_cutoff (Nat.le_add_right _ _) hx)))
      (weak (R _ (lower_cutoff (Nat.le_add_right _ _) hy))) (optimal ab hj).1.2
    rw [timesComm x.d y.d] at hi
    unfold budget at aa bb
    rw [symV (area _ _ _),←assoc] at aa bb
    first
      | exact ⟨t,q,c,m,GaugeLedger.small hj (positive _) hi aa⟩
      | exact ⟨q,t,m,c,GaugeLedger.small hj (positive _) hi bb⟩

#print axioms one_side
#print axioms exact_cap
end Spike.Stack
