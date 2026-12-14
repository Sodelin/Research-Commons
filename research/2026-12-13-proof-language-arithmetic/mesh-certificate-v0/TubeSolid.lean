import TubeCenter
set_option autoImplicit false
namespace TubeFTC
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

open RealGrid (Partition)
open ClosureTag (Inside Adheres)
open PiecewiseMesh (pair)
open FamilyFTC (changeAt)

-- A completed ordinate must adhere at every accuracy, regardless of cell width.
inductive Solid (H : NameGraph) (a b : Value) (k : Int) : Point → Point → Family → Prop where
  | leaf {X Y T Z} : CutHost.less X Y → RealGrid.Fine k X Y → RealGrid.Tagged X T Y →
      Exact H a b T Z → Solid H a b k X Y (RealGrid.score X Y Z)
  | join {X Y Z S U} : Solid H a b k X Y S → Solid H a b k Y Z U → Solid H a b k X Z (pair S U)

theorem realize {S} (p : Solid H a b k X Y S) (hk : 0<k) :
    Partition (graph H k) a b k X Y S := by
  induction p with
  | leaf z f t g => exact .leaf z f t (g k hk)
  | join _ _ h g => exact .join h g

theorem inside (e : Adheres G a b T Z) : Inside a b T := by
  obtain ⟨_,l⟩ := Z.left
  obtain ⟨_,r⟩ := Z.right
  constructor
  · intro p pa
    apply (T.core.locate _ _ pa).resolve_right
    intro h
    obtain ⟨_,u⟩ := T.left
    obtain ⟨_,_,az,_,_,_,ta,_,_⟩ := e _ _ _ _ u h l r
    exact noLt az ta
  · intro p bp
    apply (T.core.locate _ _ bp).resolve_left
    intro h
    obtain ⟨_,u⟩ := T.right
    obtain ⟨_,_,_,zb,_,bt,_,_,_⟩ := e _ _ _ _ h u l r
    exact noLt zb bt

theorem fill (ab : lt a b) (s : Total P a b) (d : Domain H a b) (c : Secants P H a b)
    {S : Family} (p : Partition G a b k X Y S) : ∃ R, Solid H a b k X Y R := by
  induction p with
  | @leaf X Y T Z z f t g =>
    obtain ⟨W,e⟩ := actual ⟨center_supply ab s d c (inside g),center_cauchy ab s d c T⟩
    exact ⟨_,.leaf z f t e⟩
  | join _ _ l r =>
    obtain ⟨_,h⟩ := l
    obtain ⟨_,g⟩ := r
    exact ⟨_,.join h g⟩

def solid (H : NameGraph) (a b : Value) (X Y : Point) : Family :=
  fun n v => ∃ S, Solid H a b (stage n) X Y S ∧ Tube (stage n) S v

theorem solid_supply (ab : lt a b) (s : Total P a b) (d : Domain H a b) (c : Secants P H a b)
    (e : Span a b X Y) : Supply (solid H a b X Y) := by
  intro n
  obtain ⟨_,p⟩ := RealWindow.every (dense ab s d c (positive n)) e n
  obtain ⟨R,r⟩ := fill ab s d c p
  obtain ⟨v,h⟩ := GridReadout.possible (realize r (positive n)) (positive n)
  exact ⟨v,n,Nat.le_refl _,R,r,h⟩

theorem subset (e : Late (solid H a b X Y) n v) : Late (readings H a b X Y) n v := by
  obtain ⟨i,h,S,r,t⟩ := e
  exact ⟨i,h,S,realize r (positive i),t⟩

theorem fully_real (ab : lt a b) (s : Total P a b) (d : Domain H a b) (c : Secants P H a b)
    (e : Span a b X Y) :
    Supply (solid H a b X Y) ∧ IsCut (solid H a b X Y) ∧
    Supply (changeAt a b P X Y) ∧ IsCut (changeAt a b P X Y) ∧
    ∀ p, (Lower (solid H a b X Y) p ↔ Lower (changeAt a b P X Y) p) ∧
         (Upper (solid H a b X Y) p ↔ Upper (changeAt a b P X Y) p) := by
  have t := solid_supply ab s d c e
  obtain ⟨u,g⟩ := supplied_change ab s d c e
  have h := identify ab s d c e
  have j : Agree (solid H a b X Y) (changeAt a b P X Y) := by
    constructor
    · intro k hk
      obtain ⟨i,f⟩ := h.1 k hk
      exact ⟨i,fun _ _ p q => f _ _ (subset p) q⟩
    intro k hk
    obtain ⟨i,f⟩ := h.2 k hk
    exact ⟨i,fun _ _ p q => f _ _ p (subset q)⟩
  exact ⟨t,CleanCut.cut t (WeakAnchored.through u j.1 j.2),u,CleanCut.cut u g,FixedSorted.both t u j⟩

#print axioms realize
#print axioms inside
#print axioms fill
#print axioms solid_supply
#print axioms subset
#print axioms fully_real
end TubeFTC
