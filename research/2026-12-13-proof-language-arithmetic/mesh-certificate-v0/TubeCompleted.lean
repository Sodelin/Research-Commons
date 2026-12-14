import TubeMixed
import FamilyCompleted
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

open FamilyFTC (changeAt)
-- Actual represented mesh trees, with arbitrary represented internal seams
-- and tags in their own closed cells. Each leaf uses graph closure of
-- independently tubed rational observations at the requested precision.
def readings (H : NameGraph) (a b : Value) (X Y : Point) : Family :=
  fun n v => RealWindow.readings (graph H (stage n)) a b X Y n v

-- Simultaneous domain approximations do not require equal depths of
-- the two endpoint evaluations. Any requested later depth can be imposed.
theorem at_edges (ab : lt a b) (s : Total P a b) (d : Domain H a b) (c : Secants P H a b)
    (ax : le a x) (xy : lt x y) (yb : le y b)
    (l : Late (guess X) n x) (u : Late (guess Y) n y) (j : Nat) :
    ∃ v, Late (difference (P y) (P x)) j v ∧ Late (changeAt a b P X Y) n v := by
  have xb := trans (weak xy) yb
  have ay := trans ax (weak xy)
  obtain ⟨i,h⟩ := eligible ab s d c ax xb n
  obtain ⟨r,g⟩ := eligible ab s d c ay yb n
  obtain ⟨v,p⟩ := s _ ax xb (j+i)
  obtain ⟨w,q⟩ := s _ ay yb (j+r)
  exact ⟨_,PrimitiveIncrement.late.mpr ⟨w,v,lower_cutoff (Nat.le_add_right _ _) q,
    lower_cutoff (Nat.le_add_right _ _) p,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨w,v,⟨n,Nat.le_refl _,y,u,ay,yb,g _ (lower_cutoff (Nat.le_add_left _ _) q)⟩,
      ⟨n,Nat.le_refl _,x,l,ax,xb,h _ (lower_cutoff (Nat.le_add_left _ _) p)⟩,rfl⟩⟩

theorem supplied_change (ab : lt a b) (s : Total P a b) (d : Domain H a b) (c : Secants P H a b)
    (e : Span a b X Y) : Supply (changeAt a b P X Y) ∧ Cauchy (changeAt a b P X Y) := by
  refine ⟨?_,PrimitiveIncrement.below (stable_extension ab s d c Y) (stable_extension ab s d c X)⟩
  intro n
  obtain ⟨x,y,_,_,ax,xy,yb,l,u,_,_⟩ := RealWindow.edges (dense ab s d c (positive 0)) e n
  obtain ⟨v,_,h⟩ := at_edges ab s d c ax xy yb l u n
  exact ⟨v,h⟩

private theorem combine (h : Near (2*k) x y) (g : Near (2*k) y z) : Near k x z :=
  ⟨fun bad => (RelationalTail.split bad y).elim h.1 g.1,
   fun bad => (RelationalTail.split bad y).elim g.2 h.2⟩



theorem supplied_real (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) (e : Span a b X Y) : Supply (readings H a b X Y) := by
  intro n
  obtain ⟨S,t⟩ := RealWindow.every (dense ab s d c (positive n)) e n
  obtain ⟨v,f⟩ := GridReadout.possible t (positive n)
  exact ⟨v,n,Nat.le_refl _,S,t,f⟩

-- A single threshold works for every positive represented subwindow.
-- Every late reading approaches arbitrarily late endpoint differences.
theorem replay (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) (hk : 0<k) :
    ∃ n, ∀ X Y, Span a b X Y → ∀ w, Late (readings H a b X Y) n w →
      ∀ i, ∃ v, Late (changeAt a b P X Y) i v ∧ Near k w v := by
  have q : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,f⟩ := block ab s d c q
  obtain ⟨a',u⟩ := oneRep q
  refine ⟨m+a',?_⟩
  rintro X Y e w ⟨j,mj,S,t,p,r⟩ i
  have kj : 2*k ≤ stage j := u.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) mj)
  obtain ⟨l,R⟩ := RealGrid.synchronize t (positive j) p
  obtain ⟨x,y,_,_,ax,xy,yb,z,z',_,_⟩ := RealWindow.edges (dense ab s d c (positive 0)) e (i+l)
  obtain ⟨v,hv,g⟩ := R x y (lower_cutoff (Nat.le_add_left _ _) z)
    (lower_cutoff (Nat.le_add_left _ _) z')
  obtain ⟨r',near⟩ := f _ (Nat.le_trans (Nat.le_add_right _ _) mj) _ _ _ ax yb g
  obtain ⟨B,late,eB⟩ := at_edges ab s d c ax xy yb (lower_cutoff (Nat.le_add_right _ _) z)
    (lower_cutoff (Nat.le_add_right _ _) z') r'
  exact ⟨B,eB,combine (RationalProgram.clip q kj (r v hv)) (near _ late)⟩

theorem identify (ab : lt a b) (s : Total P a b) (d : Domain H a b) (c : Secants P H a b)
    (e : Span a b X Y) : Agree (readings H a b X Y) (changeAt a b P X Y) := by
  have near (k : Int) (hk : 0<k) :
      Close k (readings H a b X Y) (changeAt a b P X Y) := by
    have q : 0<2*k := mulPos (positive 1) hk
    obtain ⟨n,f⟩ := replay ab s d c q
    obtain ⟨i,r⟩ := (supplied_change ab s d c e).2 _ q
    refine ⟨n+i,?_⟩
    intro x y hx hy
    obtain ⟨v,hv,h⟩ := f _ _ e x (lower_cutoff (Nat.le_add_right _ _) hx) i
    have z := lower_cutoff (Nat.le_add_left _ _) hy
    exact combine h ⟨r _ _ z hv,r _ _ hv z⟩
  constructor <;> intro k hk <;> obtain ⟨n,f⟩ := near k hk
  · exact ⟨n,fun _ _ x y => (f _ _ x y).2⟩
  exact ⟨n,fun _ _ x y => (f _ _ y x).1⟩

theorem completed (ab : lt a b) (s : Total P a b) (d : Domain H a b) (c : Secants P H a b)
    (e : Span a b X Y) :
    Supply (readings H a b X Y) ∧ IsCut (readings H a b X Y) ∧
    Supply (changeAt a b P X Y) ∧ IsCut (changeAt a b P X Y) ∧
    ∀ p, (Lower (readings H a b X Y) p ↔ Lower (changeAt a b P X Y) p) ∧
         (Upper (readings H a b X Y) p ↔ Upper (changeAt a b P X Y) p) := by
  have t := supplied_real ab s d c e
  obtain ⟨u,g⟩ := supplied_change ab s d c e
  have h := identify ab s d c e
  exact ⟨t,CleanCut.cut t (WeakAnchored.through u h.1 h.2),u,CleanCut.cut u g,FixedSorted.both t u h⟩

#print axioms at_edges
#print axioms supplied_change
#print axioms supplied_real
#print axioms replay
#print axioms identify
#print axioms completed
end TubeFTC
