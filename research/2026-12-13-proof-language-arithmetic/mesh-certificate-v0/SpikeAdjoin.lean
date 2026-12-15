import SpikeSite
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


variable {P Q : Point → Prop}


-- Every witnessed diameter bound survives adjoining the completed test point.
theorem adjoin (s : Active F a b T) (h : Small F a b T)
    (p : Around F a b T P) (g : ∀ X Y, P X → P Y → Radius X Y d)
    (w : P E) : Radius (completed s h) E d := by
  apply from_corners (radius_nn (g _ _ w w))
  · rintro u v ⟨t,ut,f⟩ r
    obtain ⟨X,x,l⟩ := (p.meet f).hit s
    exact transV (weak ut) (single_corner (g _ _ x w) l r)
  rintro u v l ⟨t,tv,f⟩
  obtain ⟨X,x,r⟩ := (p.meet f).hit s
  exact transV (single_corner (g _ _ w x) l r) (both (weak tv) (refl _))

theorem converges (s : Active F a b T) (h : Small F a b T) :
    LimitAt F a b T (completed s h) := by
  intro j hj
  obtain ⟨P,c,d⟩ := h _ hj
  exact c.map (fun _ w => adjoin s h c d w)

theorem tight (s : Active F a b T) :
    Small F a b T ↔ ∃ Z, LimitAt F a b T Z :=
  ⟨fun h => ⟨_,converges s h⟩,by rintro ⟨Z,h⟩; exact small_of_limit h⟩

theorem no_apart (s : Active F a b T) (f : LimitAt F a b T X)
    (g : LimitAt F a b T Y) : ¬less X Y := by
  rintro ⟨u,r,l⟩
  obtain ⟨t,tu,xt⟩ := X.core.right _ r
  obtain ⟨v,uv,yv⟩ := Y.core.left _ l
  have hk := mulPos t.pos u.pos
  have h := mulPos (positive 1) hk
  have a' : Around F a b T (fun W => Radius X W (unit h)) := f _ h
  have b' : Around F a b T (fun W => Radius Y W (unit h)) := g _ h
  obtain ⟨W,x,y⟩ := (a'.meet b').hit s
  have c := relax (triangle y (reverse_radius x)) (asle (half_allowance hk))
  exact noLt (transV (single_corner c yv xt) (allowance tu hk (refl _))) uv

theorem unique_limit (s : Active F a b T) (f : LimitAt F a b T X)
    (g : LimitAt F a b T Y) : CutHost.Same X Y := by
  have ij : ∀ A B : Point, (¬less A B) → ∀ p, (B.L p → A.L p) ∧ (A.U p → B.U p) := by
    intro A B n p
    constructor
    · intro h
      obtain ⟨q,t,b⟩ := B.core.left _ h
      exact (A.core.locate _ _ t).resolve_right (fun a => n ⟨q,a,b⟩)
    intro h
    obtain ⟨q,t,a⟩ := A.core.right _ h
    exact (B.core.locate _ _ t).resolve_left (fun b => n ⟨q,a,b⟩)
  intro p
  obtain ⟨i,j⟩ := ij _ _ (no_apart s f g) p
  obtain ⟨k,l⟩ := ij _ _ (no_apart s g f) p
  exact ⟨⟨k,i⟩,⟨j,l⟩⟩

#print axioms adjoin
#print axioms converges
#print axioms tight
#print axioms no_apart
#print axioms unique_limit
end Spike.Stack
