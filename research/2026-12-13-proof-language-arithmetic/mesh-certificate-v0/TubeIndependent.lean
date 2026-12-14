import TubeShadow
set_option autoImplicit false
namespace TubeSlope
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

open TubeFTC (Domain Secants Accept)
variable {K : NameGraph}

-- Neither graph need agree on, or even supply, a common rational site.
def pool (H K : NameGraph) : NameGraph := fun x U => H x U ∨ K x U

theorem combine_secants (h : Secants P H a b) (t : Secants P K a b) :
    Secants P (pool H K) a b := by
  intro k hk
  obtain ⟨i,hi,f⟩ := h _ hk
  obtain ⟨j,hj,g⟩ := t _ hk
  have l : i≤i+j := by
    have e := orderJoin (refl i) (weak hj)
    rw [Int.add_zero] at e
    exact e
  have r : j≤i+j := by
    have e := orderJoin (weak hi) (refl j)
    rw [comm 0,Int.add_zero] at e
    exact e
  refine ⟨i+j,tri hi l,?_⟩
  rintro x y u V ax xy yb near e ⟨p,v⟩
  rcases p with p|p
  · exact f _ _ _ _ ax xy yb (fun z => near (tri z (rightScale ((gap _ _).mp xy) l))) e ⟨p,v⟩
  exact g _ _ _ _ ax xy yb (fun z => near (tri z (rightScale ((gap _ _).mp xy) r))) e ⟨p,v⟩

theorem adjacent_sites (d : Domain K a b) (ax : le a x) (xb : le x b)
    (px : lt p x) (xq : lt x q) (hm : 0<m) :
    ∃ y V, le a y ∧ le y b ∧ lt p y ∧ lt y q ∧ Accept K y V ∧ Near m y x := by
  have notSep : ¬Sep m x x := fun h => noLt (refl _) (RelationalTail.pos hm h)
  obtain ⟨lx,xr⟩ := (interval hm).mpr ⟨notSep,notSep⟩
  obtain ⟨l,pl,ll,lx⟩ : ∃ l, le p l ∧ le (low x m hm) l ∧ lt l x := by
    by_cases z : p.v*(low x m hm).d < (low x m hm).v*p.d
    · exact ⟨_,weak z,refl _,lx⟩
    exact ⟨_,refl _,order z,px⟩
  obtain ⟨r,rq,rr,e⟩ := BoundedSeam.smaller q (high x m hm)
  have xr' : lt x r := e.elim (fun i => i.symm ▸ xq) (fun i => i.symm ▸ xr)
  obtain ⟨y,V,ay,yb,ly,yr,h⟩ := d x l r ax xb lx xr'
  exact ⟨y,V,ay,yb,(show (rat y).L p from CutAudit.down (rat y).core pl ly),
    CutAudit.up (rat y).core rq yr,h,(interval hm).mp
    ⟨CutAudit.down (rat y).core ll ly,CutAudit.up (rat y).core rr yr⟩⟩

theorem dense_shadow (ab : lt a b) (s : Total P a b) (d : Domain K a b)
    (h : Secants P H a b) (g : Secants P K a b) : Shadows H K a b := by
  have u : Domain (pool H K) a b := by
    intro x p q ax xb px xq
    obtain ⟨y,V,ay,yb,py,yq,t⟩ := d _ _ _ ax xb px xq
    exact ⟨y,V,ay,yb,py,yq,.inr t.1,t.2⟩
  intro x U ax xb t p q px xq k hk
  obtain ⟨m,hm,f⟩ := TubeFTC.uniform ab s u (combine_secants h g) hk
  obtain ⟨y,V,ay,yb,py,yq,v,n⟩ := adjacent_sites d ax xb px xq hm
  exact ⟨y,V,ay,yb,py,yq,v,f _ _ _ _ ay yb ax xb ⟨.inr v.1,v.2⟩ ⟨.inl t.1,t.2⟩ n⟩

theorem independent_graph (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (e : Domain K a b) (h : Secants P H a b) (g : Secants P K a b) :
    Recoding H K a b :=
  fun _ _ => ⟨carries (dense_shadow ab s e h g),carries (dense_shadow ab s d g h)⟩

theorem independent_rows (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (e : Domain K a b) (h : Secants P H a b) (g : Secants P K a b)
    (l : CutHost.Same X A) (r : CutHost.Same Y B) :
    oriented H a b X Y n v ↔ oriented K a b A B n v :=
  recode (independent_graph ab s d e h g) l r

#print axioms combine_secants
#print axioms adjacent_sites
#print axioms dense_shadow
#print axioms independent_graph
#print axioms independent_rows
end TubeSlope
