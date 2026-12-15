import SpikeSelection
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

-- Every rational lower bound y-x on R-L is paid by a single selection.
-- No attained supremum, infimum, or chosen value of the secant is used.
def Debit (F : Data) (n : Nat) (X Y : Point) (L R : Family) :=
  ∀ x y, Upper L x → Lower R y →
    ∃ P, Selection F n X Y P ∧ ∀ d, P d → le (width x y) d

def LowTag (F : Data) (X Y : Point) (L : Family) :=
  ∀ x, Upper L x → ∃ T A, Tagged X T Y ∧ F T A ∧ Upper (score X Y A) x

def HighTag (F : Data) (X Y : Point) (R : Family) :=
  ∀ y, Lower R y → ∃ T A, Tagged X T Y ∧ F T A ∧ Lower (score X Y A) y

theorem Debit.cell (o : less X Y) (f : Fine (stage n) X Y)
    (l : LowTag F X Y L) (r : HighTag F X Y R) : Debit F n X Y L R := by
  intro x y u v
  obtain ⟨T,A,t,a,h⟩ := l x u
  obtain ⟨M,B,s,b,g⟩ := r y v
  by_cases q : x.v*y.d<y.v*x.d
  · have ab : ¬less B A := by
      intro w
      have z := mono o (CutHost.asymm w)
      exact noLt (weak q) (CleanCut.separated z.hi.1
        (RelationalTail.lower_transfer z.lo.1 z.bound g) h)
    refine ⟨_,.one (Nat.le_refl n) (fun _ _ e => e)
      (.leaf o f t a s b ab),?_⟩
    rintro _ ⟨p,q,i,j,c,d,e,v,rfl⟩
    have z := Invoice.leaf o f t a s b ab c d e v
    obtain ⟨_,hi,m,l⟩ := h
    obtain ⟨_,hj,n,r⟩ := g
    obtain ⟨p,q,u,v,e⟩ := z.cover (m+n)
    exact transV (rank (weak (RelationalTail.pos hi (l _ (lower_cutoff (Nat.le_add_right _ _) u))))
      (weak (RelationalTail.pos hj (r _ (lower_cutoff (Nat.le_add_left _ _) v))))) e
  have t' : Tariff F (stage n) X Y (rect X Y A A) :=
    .leaf o f t a t a (fun z => CutHost.asymm z z)
  refine ⟨_,.one (Nat.le_refl n) (fun _ _ e => e) t',fun _ h => transV ?_ (t'.nonneg _ h)⟩
  unfold le
  rw [numerator]
  change AdjacentSplice.delta y x * 1 ≤ 0 * _
  rw [timesComm _ 1,Int.one_mul,zeroTimes]
  exact order (fun z => q ((gap _ _).mpr z))

-- The seams between selected cells may be touching or separated.
-- A telescope may eliminate an internal seam on either side separately.
theorem Debit.join (a : Debit F n A B L R) (b : Debit F n C D U V)
    (w : ¬less C B) (l : PlusCuts L U S) (r : PlusCuts R V W) :
    Debit F n A D S W := by
  intro x y h g
  obtain ⟨p,q,i,j,z⟩ := (l x).2.mp h
  obtain ⟨u,v,e,f,t⟩ := (r y).1.mp g
  obtain ⟨_,d,m⟩ := a p u i e
  obtain ⟨_,c,k⟩ := b q v j f
  refine ⟨_,.more d c w,?_⟩
  rintro _ ⟨_,_,s,u,rfl⟩
  have h := rank (weak z) (weak t)
  rw [joined] at h
  exact transV h (both (m _ s) (k _ u))

theorem Debit.bound {hk : 0<k} (e : Debit F n A B L R) (h : Cheap F X Y hk n)
    (s : Rich F X Y) (l : ¬less A X) (r : ¬less Y B)
    (u : Upper L x) (v : Lower R y) : ¬Sep k x y := by
  obtain ⟨_,f,j⟩ := e x y u v
  obtain ⟨_,p,q⟩ := h.select s l r f
  exact (affordable hk).mp (TubePatch.larger (j _ p) q)

#print axioms Debit.cell
#print axioms Debit.join
#print axioms Debit.bound
end Spike.Stack.Twin
