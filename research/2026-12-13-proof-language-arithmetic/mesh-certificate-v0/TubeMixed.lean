import TubeExtension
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

open FamilyFTC (Band)
open RationalProgram.Fixed (index optimal interior)

-- A late mixed cell may use a tag just outside that cell (but in [a,b]).
-- Transfer the rational ordinate to a genuine inside tag at weaker precision.
theorem move (hk : 0<k) (hj : 2*k≤j)
    (h : Close (2*k) U V) (s : Supply V) (t : Tube j V v) : Tube k U v := by
  obtain ⟨n,f⟩ := h
  obtain ⟨m,g⟩ := t
  obtain ⟨w,d⟩ := s (n+m)
  have r := RationalProgram.clip (show 0<2*k from mulPos (positive 1) hk) hj
    (g _ (lower_cutoff (Nat.le_add_left _ _) d))
  refine ⟨n,?_⟩
  intro u e
  have i := f u w e (lower_cutoff (Nat.le_add_right _ _) d)
  exact ⟨fun bad => (RelationalTail.split bad w).elim r.1 i.2,
    fun bad => (RelationalTail.split bad w).elim i.1 r.2⟩

theorem retag (ab : lt a b) (s : Total P a b) (g : Domain H a b) (h : Secants P H a b)
    (hk : 0<k) : ∃ n : Nat, ∀ i, n≤i → ∀ x y v, le a x → lt x y → le y b →
      MixedMesh.Spot (graph H (stage i)) a b (stage i) x y v →
      ∃ t, le x t ∧ le t y ∧ graph H k t v := by
  have q : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,hm,o⟩ := uniform ab s g h q
  obtain ⟨n,f⟩ := oneRep hm
  obtain ⟨j,t⟩ := oneRep q
  refine ⟨n+j,?_⟩
  rintro i hi x y v ax xy yb ⟨z,az,zb,⟨V,p,tv⟩,e⟩
  have d := dense ab s g h hk
  have d' := FreeReflection.interior (G:=graph H k) d ax xy yb (fun _ _ _ _ w => w)
  have ir : ¬Sep k x x := fun bad => noLt (refl _) (RelationalTail.pos hk bad)
  have w := (interval hk).mpr ⟨ir,ir⟩
  obtain ⟨l,_,xl,ly,_,_,U,u,_⟩ := d' x _ _ (refl _) (weak xy) w.1 w.2
  have L : m≤stage i := f.symm ▸ stageLe (Nat.le_trans (Nat.le_add_right _ _) hi)
  have R : 2*k≤stage i := t.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) hi)
  have c := o _ _ _ _ (trans ax xl) (trans ly yb) az zb u p
    (RationalProgram.clip hm L (e _ xl ly))
  exact ⟨l,xl,ly,U,u,move hk R c p.2 tv⟩

theorem mixed (ab : lt a b) (s : Total P a b) (g : Domain H a b) (h : Secants P H a b)
    (hk : 0<k) : ∃ n : Nat, ∀ i, n≤i → ∀ x y v, le a x → le y b →
      Block (graph H (stage i)) a b (stage i) x y v → Band P x y v hk := by
  have q : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,hm,o⟩ := h (2*k) q
  obtain ⟨n,f⟩ := oneRep hm
  obtain ⟨j,t⟩ := retag ab s g h q
  refine ⟨n+j,?_⟩
  rintro i hi x y v ax yb ⟨grid,r⟩
  have L : m≤stage i := f.symm ▸ stageLe (Nat.le_trans (Nat.le_add_right _ _) hi)
  have R := t i (Nat.le_trans (Nat.le_add_left _ _) hi)
  induction r with
  | @leaf x y v xy fine spot =>
    by_cases lt' : x.v*y.d<y.v*x.d
    · obtain ⟨z,xz,zy,tag⟩ := R _ _ v ax lt' yb spot
      exact cell ab s g h hk hm (localize o hk (refl _)) ax yb xz zy
        (fun bad => fine (tri bad (rightScale ((gap _ _).mp lt') L))) tag
    have z := anti xy (order lt')
    exact FamilyFTC.zero_edge hk z (compatible ab s g h ax z yb) v
  | @join x t y p q l r a' b' ih il =>
    have at' := trans ax (StepMesh.ordered l)
    have tb := trans (StepMesh.ordered r) yb
    exact FamilyFTC.compose (s _ at' tb) (ih ax tb) (il at' yb)

private theorem join (p : Near (2*k) x y) (q : Near (2*k) y z) : Near k x z :=
  ⟨fun h => (RelationalTail.split h y).elim p.1 q.1,
    fun h => (RelationalTail.split h y).elim q.2 p.2⟩


theorem block (ab : lt a b) (s : Total P a b) (g : Domain H a b) (h : Secants P H a b)
    (hk : 0<k) : ∃ n : Nat, ∀ i, n≤i → ∀ x y v, le a x → le y b →
      Block (graph H (stage i)) a b (stage i) x y v →
      ∃ l, ∀ w, Late (difference (P y) (P x)) l w → Near k v w := by
  have d : 0<2*k := mulPos (positive 1) hk
  obtain ⟨n,p⟩ := mixed ab s g h (show 0<stage (index a b (2*k)) from positive _)
  refine ⟨n,?_⟩
  intro i hi x y v ax yb r
  have t := interior d ax yb (optimal ab d).1.2
  rw [timesComm x.d y.d] at t
  obtain ⟨l,f⟩ := p _ hi _ _ _ ax yb r _ d
  refine ⟨l,?_⟩
  intro w a'
  obtain ⟨b,a,r,l,rfl⟩ := PrimitiveIncrement.late.mp a'
  obtain ⟨u,j,o,q⟩ := f a b l r
  exact join ⟨GaugeLedger.small d (positive _) t o,GaugeLedger.small d (positive _) t q⟩
    ⟨j.2,j.1⟩

#print axioms move
#print axioms retag
#print axioms mixed
#print axioms block
end TubeFTC
