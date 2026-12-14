import TubeProjection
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

open TubeSlope (slope rate secant Recoding)

private theorem flip (h : Recoding H K a b) : Recoding K H a b :=
  fun _ _ => (h _ _).symm

theorem preserve (h : Recoding H K a b)
    (s : Late (solid H a b X Y) n v) : Late (solid K a b X Y) n v := by
  obtain ⟨i,d,S,t,g⟩ := s
  exact ⟨i,d,S,TubeSlope.retree h t,g⟩

theorem graph_integral (ab : lt a b) (s : Domain (sites H a b) a b) (h : AtSites H a b) :
    Ready (solid H a b (rat a) (rat b)) := by
  obtain ⟨l,r⟩ := integrate ab s (site_uniform h)
  have c := recoding (weak ab) s h
  constructor
  · intro n
    obtain ⟨x,g⟩ := l n
    exact ⟨x,preserve (flip c) g⟩
  intro k hk
  obtain ⟨i,f⟩ := r k hk
  exact ⟨i,fun _ _ p q => f _ _ (preserve c p) (preserve c q)⟩

theorem complete (ab : lt a b) (s : TotalGraph H a b) (h : UniformGraph H a b) :
    Ready (solid H a b (rat a) (rat b)) :=
  graph_integral ab (site_total s) (restrict_graph h)

theorem preserve_slope (h : Recoding H K a b)
    (u : Late (slope H a b X Y) n v) : Late (slope K a b X Y) n v := by
  obtain ⟨x,f,y,g,a',⟨i,r,m⟩,b',⟨j,s,p⟩,t,d⟩ := SignedQuotient.late.mp u
  have same (T : Point) : CutHost.Same T T := fun _ => ⟨Iff.rfl,Iff.rfl⟩
  exact SignedQuotient.late.mpr ⟨x,f,y,g,a',⟨i,r,TubeSlope.accum_recode h (same _) m⟩,
    b',⟨j,s,TubeSlope.accum_recode h (same _) p⟩,t,d⟩

theorem preserve_rate (h : Recoding H K a b)
    (u : Late (rate H a b X Y) n v) : Late (rate K a b X Y) n v := by
  obtain ⟨x,f,y,g,hx,hf,hy,hg,t,d⟩ := PrimitiveRate.late.mp u
  exact PrimitiveRate.late.mpr ⟨x,f,y,g,hx,hf,hy,preserve h hg,t,d⟩

theorem preserve_secant (h : Recoding H K a b)
    (u : Late (secant H a b Z X Y) n v) : Late (secant K a b Z X Y) n v := by
  obtain ⟨x,f,y,g,hx,hf,hy,hg,t,d⟩ := PrimitiveRate.late.mp u
  exact PrimitiveRate.late.mpr ⟨x,f,y,g,hx,preserve h hf,hy,preserve h hg,t,d⟩

private theorem sub (m : Close k U V) (f : ∀ n v, Late W n v → Late V n v) :
    Close k U W :=
  let ⟨i,g⟩ := m
  ⟨i,fun _ _ u v => g _ _ u (f _ _ v)⟩

def Differentiates (H : NameGraph) (a b : Value) (T : Point) :=
  ∃ Z, Exact H a b T Z ∧ (∀ Y, Exact H a b T Y → CutHost.Same Z Y) ∧
    ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, Span a b X Y →
      Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      Close k (guess Z) (rate H a b X Y) ∧
      Close k (guess Z) (slope H a b X Y) ∧ Close k (guess Z) (slope H a b Y X) ∧
      ∀ A, Span a b A X → Close k (guess Z) (secant H a b A X Y)

theorem transport (h : Recoding H K a b) (d : Differentiates K a b T) :
    Differentiates H a b T := by
  obtain ⟨Z,e,u,f⟩ := d
  refine ⟨Z,(h _ _).mpr e,fun Y j => u _ ((h _ _).mp j),?_⟩
  intro k hk
  obtain ⟨m,hm,q⟩ := f k hk
  refine ⟨m,hm,?_⟩
  intro X Y t l r
  obtain ⟨p,d,g,s⟩ := q X Y t l r
  exact ⟨sub p (fun _ _ => preserve_rate h),sub d (fun _ _ => preserve_slope h),
    sub g (fun _ _ => preserve_slope h),fun _ e => sub (s _ e) (fun _ _ => preserve_secant h)⟩

-- Includes endpoint centers, arbitrary independent signed secant readings,
-- and arbitrarily many positive represented cells. No primitive input.
theorem forward (ab : lt a b) (s : DenseLayers H a b) (h : Fine H a b) :
    Ready (solid H a b (rat a) (rat b)) ∧ ∀ T, Inside a b T → Differentiates H a b T := by
  have w := whole ab s h
  refine ⟨w,?_⟩
  intro T i
  obtain ⟨Z,e,_,u,g⟩ := TubeSlope.closed_signed w (center_cauchy h T) i
  exact ⟨Z,e,u,g⟩

theorem dense_graph (ab : lt a b) (s : Domain (sites H a b) a b) (h : AtSites H a b) :
    Ready (solid H a b (rat a) (rat b)) ∧ ∀ T, Inside a b T → Differentiates H a b T :=
  let u := site_uniform h
  ⟨graph_integral ab s h,fun T i => transport (recoding (weak ab) s h)
    ((forward ab (layers s u) (fine u)).2 T i)⟩

theorem ftc (ab : lt a b) (s : TotalGraph H a b) (h : UniformGraph H a b) :
    Ready (solid H a b (rat a) (rat b)) ∧ ∀ T, Inside a b T → Differentiates H a b T :=
  dense_graph ab (site_total s) (restrict_graph h)

#print axioms preserve
#print axioms graph_integral
#print axioms complete
#print axioms preserve_slope
#print axioms preserve_rate
#print axioms preserve_secant
#print axioms transport
#print axioms forward
#print axioms dense_graph
#print axioms ftc
end TubeUniform
