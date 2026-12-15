import DenseAnchoredFTC
set_option autoImplicit false
namespace FiniteTiltFTC
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open WindowSlope (le)
open AnchoredMean (Up tilted tilt)
open ReverseLocal (atPoint)
open SecantBand (scaled)
open AdjacentSplice (Same Sat)

-- A finite relay of comparisons. A supplied intermediate anchor need not be a
-- value of the primitive. One strict comparison is enough for the relay.
inductive Relay : Family → Family → Prop
  | edge {A B} : Up A B → Relay A B
  | left {A B C} : Supply B → Below A B → Relay B C → Relay A C
  | right {A B C} : Supply B → Relay A B → Below B C → Relay A C

variable {A B : Family} {a b : Value} {P : Value → Family} {G : Value → Value → Prop}
variable {D S j v w : Int}

theorem weak_up (h : Up A B) : Below A B := by
  obtain ⟨k,p,i,t⟩ := h
  intro j q
  exact ⟨i,fun x y l r e => noLt (weak (RelationalTail.pos p (t x y l r)))
    (RelationalTail.pos q e)⟩

theorem relay (h : Relay A B) : Up A B := by
  induction h with
  | edge e => exact e
  | left s l _ ih => exact AnchoredMean.through s l (weak_up ih) (.inr ih)
  | right s _ r ih => exact AnchoredMean.through s (weak_up ih) r (.inl ih)

-- Rational spelling conversions as in SecantBand.
private theorem ext {x y : Value} (a : x.v=y.v) (b : x.d=y.d) : x=y := by
  cases x; cases y; dsimp only at a b; cases a; cases b;rfl

private theorem low (d : 0<D) (s : 0<S) (h : 0<j) :
    scaled d w (GaugeBalls.low ⟨v,S,s⟩ j h) = EndpointTest.low d s h w v := by
  apply ext <;> dsimp only [scaled,GaugeBalls.low,EndpointTest.low]
  rw [timesSub,switch w j]
  exact switch D j S
private theorem high (d : 0<D) (s : 0<S) (h : 0<j) :
    scaled d w (GaugeBalls.high ⟨v,S,s⟩ j h) = EndpointTest.high d s h w v := by
  apply ext <;> dsimp only [scaled,GaugeBalls.high,EndpointTest.high]
  rw [distribute,switch w j]
  exact switch D j S

def Test (P : Value → Family) (x y z : Value) {j : Int} (hj : 0<j) :=
  let L := tilted P (GaugeBalls.low z j hj)
  let U := tilted P (GaugeBalls.high z j hj)
  Relay (L x) (L y) ∧ Relay (U y) (U x)

theorem bounds (d : 0<D) (s : 0<S) (hj : 0<j) (r t : Int)
    (h : Test P ⟨r,D,d⟩ ⟨t,D,d⟩ ⟨v,S,s⟩ hj) :
    let W := PrimitiveIncrement.difference (atPoint P ⟨t,D,d⟩) (atPoint P ⟨r,D,d⟩)
    Lower W (EndpointTest.low d s hj (t-r) v) ∧ Upper W (EndpointTest.high d s hj (t-r) v) := by
  have read (z u w : Value) {i : Nat} (e : Late (atPoint P z) i w) :
      Late (tilted P u z) i (tilt z u w) := by
    obtain ⟨k,t',f⟩ := e
    exact ⟨k,t',w,f,rfl⟩
  obtain ⟨k,hk,i,f⟩ := relay h.1
  obtain ⟨m,hm,o,e⟩ := relay h.2
  rw [← low,← high]
  constructor
  · refine ⟨k,hk,i,?_⟩
    intro w a'
    obtain ⟨b',a'',bv,av,rfl⟩ := PrimitiveIncrement.late.mp a'
    exact (AnchoredMean.slope_iff d).mp (f _ _ (read _ _ _ av) (read _ _ _ bv))
  · refine ⟨m,hm,o,?_⟩
    intro w a'
    obtain ⟨b',a'',bv,av,rfl⟩ := PrimitiveIncrement.late.mp a'
    exact (AnchoredMean.upper_iff d).mp (e _ _ (read _ _ _ bv) (read _ _ _ av))

-- Only cells incident to supported chart centers are tested. No rule for
-- arbitrary predicates on infinite branches, nor a real center selector.
def Atlas (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, ∀ hj : 0<j, ∃ R : Value → Nat → Prop,
    (∀ n, GaugeBalls.Finite a b R n) ∧
    (∀ x y m, R x m → Same x y → R y m) ∧
    (∀ x m, R x m → ∃ z, Sat G x z) ∧
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l<r → (t=l ∨ t=r) →
    ∀ m, R ⟨t,D,d⟩ m → (Int.ofNat m+1)*(r-l)<D →
    Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    Test P ⟨l,D,d⟩ ⟨r,D,d⟩ ⟨v,S,s⟩ hj

theorem adapted (ab : le a b) (h : Atlas P G a b) : GaugeWindow.Adapted P G a b := by
  intro j hj
  obtain ⟨R,c,u,t,q⟩ := h j hj
  exact ⟨R,GaugeLast.balls ab c u t,fun D S d s l r x v al rb lr edge m z f g =>
    bounds d s hj l r (q D S d s l r x v al rb lr edge m z f g)⟩

theorem ordinary (ab : le a b) (h : Atlas P G a b) (sp : EndpointTest.Supplied P a b)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (osc : WindowOscillation.Uniform G a b) : GaugeOrdinary.Conclusion P G a b :=
  CleanGaugeUniform.adapted ab (adapted ab h) sp cl cr osc

-- No graph-wide oscillation modulus is needed when ordinary convergence is
-- established independently. Conversely the conclusion includes Cauchy.
theorem recovery_iff (ab : le a b) (h : Atlas P G a b) (sp : EndpointTest.Supplied P a b)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) :
    GaugeOrdinary.Conclusion P G a b ↔ Cauchy (WindowAddition.window G a b) :=
  ⟨fun e => e.1,GaugeOrdinary.of_hit ab (sp _ (refl _) ab) (sp _ ab (refl _)) cl cr
    (GaugeWindow.supplied ab (adapted ab h) sp)⟩

#print axioms relay
#print axioms recovery_iff
#print axioms bounds
#print axioms adapted
#print axioms ordinary
end FiniteTiltFTC
