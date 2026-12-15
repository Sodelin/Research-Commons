import SpikePacking
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Scatter
variable {hi : 0<i} {hk : 0<k} {p q : Value}


namespace Transform
open OrientedCut (neg involution)
variable {m : Int} {R₀ : Data}

-- The graph can be partial. Relational Lipschitz condition in strict
-- cut coordinates: each positive inner output gap is paid by an inner
-- input gap, in either orientation. The constant is an integer majorant.
def Lip (R : Data) (m : Int) :=
  ∀ A B C D, R A C → R B D → ∀ x y, C.U x → D.L y → lt x y →
    ∃ a b, ((A.U a ∧ B.L b) ∨ (B.U a ∧ A.L b)) ∧
      le (width x y) (pump m (width a b))

def Lifts (F J R : Data) (X Y : Point) :=
  ∀ T Z, Tagged X T Y → J T Z → ∃ A, F T A ∧ R A Z

def Sends (F J R : Data) (X Y : Point) :=
  ∀ T A, Tagged X T Y → F T A → ∃ Z, J T Z ∧ R A Z

theorem elevate (hm : 0<m) (h : le x y) : le (pump m x) (pump m y) := by
  dsimp only [le,pump]
  rw [slide,slide]
  exact scale hm h

theorem pull (hi : 0<i) (s : Sep i x y)
    (e : le (width x y) (pump m (width a b))) : Sep (i*m) a b := by
  have q : le (unit hi) (width x y) := order (fun t => (affordable hi).mp t s)
  have w := transV q e
  dsimp only [le,unit,pump] at w
  rw [numerator a b,Int.one_mul,timesComm _ i,←slide] at w
  change b.d*a.d ≤ i*m*delta b a at w
  rw [timesComm b.d] at w
  exact w

theorem scaled (hm : 0<m) (hi : 0<i) (x y : Value) :
    Same (area x y (unit hi)) (pump m (area x y (unit (mulPos hi hm)))) := by
  dsimp only [Same,pump,area,unit]
  apply anti <;> simp only [slide,SignedOrderCore.switch,timesComm] <;> exact refl _

theorem transfer (hm : 0<m) (g : Lip R₀ m) (v : Lifts F J R₀ X Y)
    (l : ¬less A X) (r : ¬less Y B) (w : Pack J n hi A B P) :
    ∃ Q, Pack F n (mulPos hi hm) A B Q ∧
      ∀ d, Q d → ∃ e, P e ∧ Same e (pump m d) := by
  induction w with
  | skip o =>
    refine ⟨_,.skip o,?_⟩
    rintro _ rfl
    refine ⟨_,rfl,?_⟩
    dsimp only [Same,pump,atom]
    rw [timesComm m 0,zeroTimes,zeroTimes,zeroTimes]
  | @hit A B T M C D x y o f t c u z j k s =>
    have sub {Z : Point} (h : Tagged A Z B) : Tagged X Z Y :=
      ⟨fun _ t => h.1 _ (passL l t),fun _ t => h.2 _ (passU r t)⟩
    obtain ⟨C',c',a⟩ := v T C (sub t) c
    obtain ⟨D',z',b⟩ := v M D (sub u) z
    obtain ⟨p,q,w,e⟩ := g C' D' C D a b x y j k (RelationalTail.pos hi s)
    refine ⟨bill A B (mulPos hi hm),?_,?_⟩
    · rcases w with ⟨a,b⟩|⟨a,b⟩
      · exact .hit o f t c' u z' a b (pull hi s e)
      exact .hit o f u z' t c' a b (pull hi s e)
    rintro _ ⟨x,y,h,i,rfl⟩
    exact ⟨_,⟨x,y,h,i,rfl⟩,scaled hm hi x y⟩
  | @join A B C D _ _ a b w u z =>
    have ab := (CutHost.cotrans a.order C).resolve_right w
    have cd := (CutHost.cotrans b.order B).resolve_left w
    obtain ⟨_,a,t⟩ := u l (CutHost.asymm ((CutHost.cotrans cd Y).resolve_right r))
    obtain ⟨_,b,s⟩ := z (CutHost.asymm ((CutHost.cotrans ab X).resolve_left l)) r
    refine ⟨_,.join a b w,?_⟩
    rintro _ ⟨x,y,i,j,rfl⟩
    obtain ⟨_,c,f⟩ := t _ i
    obtain ⟨_,d,h⟩ := s _ j
    exact ⟨_,⟨_,_,c,d,rfl⟩,by rw [split_cost];exact carryAdd f h⟩

theorem sparse (hm : 0<m) (g : Lip R₀ m) (v : Lifts F J R₀ X Y) (s : Sparse F X Y) :
    Sparse J X Y := by
  intro i hi k hk
  obtain ⟨n,h⟩ := s _ (mulPos hi hm) _ (mulPos hk hm)
  refine ⟨n,?_⟩
  intro A B P l r w
  obtain ⟨Q,d,t⟩ := transfer hm g v l r w
  obtain ⟨x,e,f⟩ := h A B Q l r d
  obtain ⟨y,p,q⟩ := t _ e
  exact ⟨y,p,TubePatch.larger (asle q) ((Dust.affordable_zero hk).mpr (small_pump hk hm f))⟩

#print axioms elevate
#print axioms pull
#print axioms scaled
#print axioms transfer
#print axioms sparse
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin
