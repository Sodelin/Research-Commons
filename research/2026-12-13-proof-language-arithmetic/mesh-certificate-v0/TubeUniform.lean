import TubeIndependent
set_option autoImplicit false
namespace TubeUniform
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

-- Only one layer with the requested oscillation control is needed for each
-- target. The supported families need not individually be Cauchy.
def Fine (H : NameGraph) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ j m : Int, 0<j ∧ 0<m ∧ ∀ x y v w,
    le a x → le x b → le a y → le y b → graph H j x v → graph H j y w →
      Near m x y → Near k v w

def DenseLayers (H : NameGraph) (a b : Value) :=
  ∀ k : Int, 0<k → Dense (graph H k) a b

def Uniform (H : NameGraph) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ x y U V,
    le a x → le x b → le a y → le y b → Accept H x U → Accept H y V →
      Near m x y → Close k U V

theorem layers (d : Domain H a b) (h : Uniform H a b) : DenseLayers H a b := by
  intro k hk x p q ax xb px xq
  obtain ⟨y,V,ay,yb,py,yq,g⟩ := d x p q ax xb px xq
  obtain ⟨m',hm',f'⟩ := h k hk
  have e : ¬Sep m' y y := fun z => noLt (refl _) (RelationalTail.pos hm' z)
  obtain ⟨n,t⟩ := f' _ _ _ _ ay yb ay yb g g ⟨e,e⟩
  obtain ⟨v,u⟩ := g.2 n
  exact ⟨y,v,ay,yb,py,yq,V,g,n,fun _ r => t v _ u r⟩

theorem fine (h : Uniform H a b) : Fine H a b := by
  intro k hk
  have p := mulPos (positive 1) hk
  have q := mulPos (positive 1) p
  obtain ⟨m,hm,f⟩ := h _ q
  refine ⟨_,m,q,hm,?_⟩
  rintro x y v w ax xb ay yb ⟨U,u,t⟩ ⟨V,g,i,o⟩ n
  obtain ⟨l,r⟩ := TubeFTC.move p (refl _) (NamedContinuity.reverse
    (f _ _ _ _ ax xb ay yb u g n)) u.2 t
  obtain ⟨z,a⟩ := g.2 (l+i)
  have L := r _ (lower_cutoff (Nat.le_add_right _ _) a)
  have kl := rightScale p (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at kl
  have R := RationalProgram.clip p kl (o _ (lower_cutoff (Nat.le_add_left _ _) a))
  exact ⟨fun bad => (RelationalTail.split bad z).elim L.1 R.2,
    fun bad => (RelationalTail.split bad z).elim R.1 L.2⟩

theorem center_supply (ab : lt a b) (d : DenseLayers H a b) (t : ClosureTag.Inside a b T) : Supply (center H a b T) := by
  intro n
  obtain ⟨_,l,r,p,q,w,_⟩ := ClosureTag.exists_estimate T (positive n)
  obtain ⟨x,ax,xb,lx,xr,_⟩ := IntrinsicCharts.common (weak ab) T.core t.1 t.2 p q p q
  obtain ⟨z,v,az,zb,lz,zr,h⟩ := d _ (positive n) x l r ax xb lx xr
  exact ⟨v,n,Nat.le_refl _,z,⟨n,Nat.le_refl _,l,r,p,q,w,weak lz,weak zr⟩,az,zb,h⟩


theorem center_cauchy (h : Fine H a b) (X : Point) : Cauchy (center H a b X) := by
  intro k hk
  obtain ⟨j,m,hj,hm,f⟩ := h _ hk
  obtain ⟨n,p⟩ := oneRep hj
  obtain ⟨i,r⟩ := (RealGrid.ready X).2 _ hm
  refine ⟨n+i,?_⟩
  rintro x y ⟨u,s,v,t,av,vb,g⟩ ⟨l,o,w,e,aw,wb,h⟩
  have a' : j ≤ stage u := p.symm ▸ stageLe (Nat.le_trans (Nat.le_add_right _ _) s)
  have b' : j ≤ stage l := p.symm ▸ stageLe (Nat.le_trans (Nat.le_add_right _ _) o)
  have z := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) s) t
  have q := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) o) e
  exact (f _ _ _ _ av vb aw wb (clip hj a' g) (clip hj b' h) ⟨r _ _ q z,r _ _ z q⟩).2

theorem fill (ab : lt a b) (d : DenseLayers H a b) (c : Fine H a b)
    {S : Family} (p : RealGrid.Partition G a b k X Y S) : ∃ R, Solid H a b k X Y R := by
  induction p with
  | @leaf X Y T Z z f t g =>
    obtain ⟨W,e⟩ := TubeFTC.actual ⟨center_supply ab d (TubeFTC.inside g),center_cauchy c T⟩
    exact ⟨_,.leaf z f t e⟩
  | join _ _ l r =>
    obtain ⟨_,h⟩ := l
    obtain ⟨_,g⟩ := r
    exact ⟨_,.join h g⟩

theorem solid_supply (ab : lt a b) (d : DenseLayers H a b) (c : Fine H a b)
    (e : Span a b X Y) : Supply (solid H a b X Y) := by
  intro n
  obtain ⟨_,p⟩ := RealWindow.every (d _ (positive n)) e n
  obtain ⟨R,r⟩ := fill ab d c p
  obtain ⟨v,h⟩ := GridReadout.possible (TubeFTC.realize r (positive n)) (positive n)
  exact ⟨v,n,Nat.le_refl _,R,r,h⟩


#print axioms layers
#print axioms fine
#print axioms center_supply
#print axioms center_cauchy
#print axioms fill
#print axioms solid_supply
end TubeUniform
