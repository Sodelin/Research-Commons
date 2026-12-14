import TubeSeam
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
open ClosureTag (Adheres)
open RateGate (Ready)

-- All supported nearby rational inputs, with arbitrarily accurate
-- independent ordinate certificates. No fixed stage cut defines the point.
def center (H : NameGraph) (a b : Value) (T : Point) : Family :=
  fun n v => ∃ x, Late (guess T) n x ∧ le a x ∧ le x b ∧ graph H (stage n) x v

theorem center_supply (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) (t : ClosureTag.Inside a b T) : Supply (center H a b T) := by
  intro n
  obtain ⟨_,l,r,p,q,w,_⟩ := ClosureTag.exists_estimate T (positive n)
  obtain ⟨x,ax,xb,lx,xr,_⟩ := IntrinsicCharts.common (weak ab) T.core t.1 t.2 p q p q
  obtain ⟨z,v,az,zb,lz,zr,h⟩ := dense ab s d c (positive n) x l r ax xb lx xr
  exact ⟨v,n,Nat.le_refl _,z,⟨n,Nat.le_refl _,l,r,p,q,w,weak lz,weak zr⟩,az,zb,h⟩

theorem center_transfer (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ X Y, Close m (guess X) (guess Y) →
      Close k (center H a b X) (center H a b Y) := by
  have p : 0<2*k := mulPos (positive 1) hk
  have q : 0<2*(2*k) := mulPos (positive 1) p
  obtain ⟨m,hm,f⟩ := uniform ab s d c q
  obtain ⟨n,t⟩ := oneRep q
  refine ⟨m,hm,?_⟩
  rintro X Y ⟨i,o⟩
  refine ⟨i+n,?_⟩
  rintro v w ⟨j,ij,x,l,ax,xb,U,u,G⟩ ⟨z,iz,y,r,ay,yb,V,b',F⟩
  have J := Nat.le_trans (Nat.le_add_right _ _) ij
  have Z := Nat.le_trans (Nat.le_add_right _ _) iz
  have C : 2*(2*k) ≤ stage j := t.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) ij)
  have D : 2*(2*k) ≤ stage z := t.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) iz)
  have A := f _ _ _ _ ax xb ay yb u b' (o _ _ (lower_cutoff J l) (lower_cutoff Z r))
  obtain ⟨i',vg⟩ := move p C (NamedContinuity.reverse A) u.2 G
  obtain ⟨j',wg⟩ := F
  obtain ⟨q',h⟩ := b'.2 (i'+j')
  have L := vg _ (lower_cutoff (Nat.le_add_right _ _) h)
  have m' := rightScale p (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at m'
  have R := RationalProgram.clip p (tri m' D) (wg _ (lower_cutoff (Nat.le_add_left _ _) h))
  exact ⟨fun bad => (RelationalTail.split bad q').elim L.1 R.2,
    fun bad => (RelationalTail.split bad q').elim R.1 L.2⟩

theorem center_cauchy (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) (X : Point) : Cauchy (center H a b X) := by
  intro k hk
  obtain ⟨_,hm,t⟩ := center_transfer ab s d c hk
  have r := (RealGrid.ready X).2
  obtain ⟨i,f⟩ := t X X (NamedContinuity.close_of_agree ⟨r,r⟩ hm)
  exact ⟨i,fun _ _ v w => (f _ _ v w).2⟩

def Exact (H : NameGraph) (a b : Value) (T Z : Point) :=
  ∀ k : Int, 0<k → Adheres (graph H k) a b T Z

theorem actual (t : Ready (center H a b T)) : ∃ Z, Exact H a b T Z := by
  obtain ⟨l,r⟩ := CleanCut.inhabited t.1 t.2
  let F := center H a b T
  let Z : Point := ⟨Lower F,Upper F,MetricChart.core t.1 t.2,l,r⟩
  refine ⟨Z,?_⟩
  rintro k hk p q x y tp tq ⟨i,hi,u,f⟩ ⟨j,hj,v,g⟩
  obtain ⟨m,o⟩ := RealGrid.left tp
  obtain ⟨n,h⟩ := RealGrid.right tq
  obtain ⟨a',b'⟩ := oneRep hk
  let R := (u+v)+((m+n)+a')
  obtain ⟨w,late⟩ := t.1 R
  have l' : u+v≤R := Nat.le_add_right _ _
  have r' : (m+n)+a'≤R := Nat.le_add_left _ _
  have z₁ := RelationalTail.pos hi (f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) l') late))
  have z₂ := RelationalTail.pos hj (g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) l') late))
  obtain ⟨s,rs,z,ts,az,zb,c⟩ := late
  have K : k≤stage s := b'.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans r' rs))
  have mn : m+n ≤ s := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans r' rs)
  exact ⟨z,w,az,zb,clip hk K c,o _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) mn) ts),
    h _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) mn) ts),z₁,z₂⟩

theorem exact_agree (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) (e : Exact H a b T Z) :
    Agree (center H a b T) (guess Z) := by
  have common (n : Nat) : ∃ v, Late (center H a b T) n v ∧ Late (guess Z) n v := by
    obtain ⟨_,l,r,p,q,w,_⟩ := ClosureTag.exists_estimate T (positive n)
    obtain ⟨_,i,j,g,f,z,_⟩ := ClosureTag.exists_estimate Z (positive n)
    obtain ⟨x,v,ax,xb,u,lx,xr,iv,vj⟩ := e _ (positive n) l r i j p q g f
    exact ⟨v,⟨n,Nat.le_refl _,x,⟨n,Nat.le_refl _,l,r,p,q,w,weak lx,weak xr⟩,ax,xb,u⟩,
      ⟨n,Nat.le_refl _,i,j,g,f,z,weak iv,weak vj⟩⟩
  have m : Supply (center H a b T) := fun n => let ⟨v,h,_⟩ := common n; ⟨v,h⟩
  have p := (RealGrid.ready Z)
  have q := center_cauchy ab s d c T
  apply (RelationalTail.same_iff m p.1 q p.2).mpr
  apply JoinAudit.exact_enough m p.1 q p.2
  intro n
  obtain ⟨v,l,r⟩ := common n
  exact ⟨v,v,l,r,rfl⟩

#print axioms center_supply
#print axioms center_transfer
#print axioms center_cauchy
#print axioms actual
#print axioms exact_agree
end TubeFTC
