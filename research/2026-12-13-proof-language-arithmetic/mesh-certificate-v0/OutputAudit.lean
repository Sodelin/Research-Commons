import CanonicalRate
import GaugeMiss
set_option autoImplicit false
namespace OutputAudit
open ModulusZone (Value)
open CutAudit (Core lt)
open RelationalTail (Family Supply Lower Upper Sep)
open SignedOrderCore
open WindowSlope (le)
open CanonicalCut (name)
open BoundedGrid (lo hi)
open GaugeMiss (P)
open ReverseLocal (atPoint)
variable {L U : Value → Prop} {a b : Value} {G : Value → Value → Prop}

def Proper (L U : Value → Prop) := (∃ x, L x) ∧ (∃ y, U y)

theorem supply_iff (c : Core L U) : Supply (name L U) ↔ Proper L U := by
  constructor
  · intro h
    obtain ⟨x,_,_,lx,y,uy,_⟩ := h 0
    exact ⟨⟨x,lx⟩,⟨y,uy⟩⟩
  rintro ⟨⟨_,l⟩,⟨_,u⟩⟩
  exact CanonicalCut.supply c l u

private theorem self (x : Value) : ¬Sep 1 x x :=
  fun h => noLt (refl _) (RelationalTail.pos (positive 0) h)

theorem bounded (left : ∀ x, lt x a → L x) (right : ∀ y, lt b y → U y) :
    Proper L U :=
  ⟨⟨_,left _ (((GaugeBalls.interval (positive 0)).mpr ⟨self a,self a⟩).1)⟩,
    ⟨_,right _ (((GaugeBalls.interval (positive 0)).mpr ⟨self b,self b⟩).2)⟩⟩

def top (_ : Value) := True
def bot (_ : Value) := False

theorem infinity : Core top bot ∧ Core bot top :=
  ⟨⟨fun _ _ e => e,fun _ _ _ => .inl trivial,
    fun x _ => ⟨_,((GaugeBalls.interval (positive 0)).mpr ⟨self x,self x⟩).2,trivial⟩,
    fun _ e => False.elim e⟩,
   ⟨fun _ e _ => e,fun _ _ _ => .inr trivial,fun _ e => False.elim e,
    fun x _ => ⟨_,((GaugeBalls.interval (positive 0)).mpr ⟨self x,self x⟩).1,trivial⟩⟩⟩

-- The two-sided slope tests and density trap both become vacuous if
-- either slope predicate lacks an inhabitant.
def Loose (F : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ H I V W, Core H I ∧ (∃ h, H h) ∧ (∃ i, I i) ∧
      Core V W ∧ CenteredGraph.Trap G a b L U V W ∧
      (∀ x, le a x → le x b → ¬L x → ¬U x →
        (∀ t, H t → Lower (atPoint F x) t) ∧ (∀ t, I t → Upper (atPoint F x) t)) ∧
      PrimitiveRate.Probe F a b (name L U) (name H I) L U V W

theorem automatic : Loose P G a b := by
  intro L U _ _ _
  obtain ⟨H,I,c,l,r⟩ := PointCoherence.rational lo
  have d := bounded (a:=lo) (b:=lo) (L:=H) (U:=I) (fun x => (l x).mpr) (fun x => (r x).mpr)
  refine ⟨H,I,top,bot,c,d.1,d.2,infinity.1,fun _ _ _ e => False.elim e,?_,
    fun _ _ _ e => False.elim e⟩
  intro x _ _ _ _
  have f := RationalAnchor.strict (F:=atPoint P x) (q:=lo)
    (fun n => ⟨lo,⟨n,Nat.le_refl _,x,rfl,rfl⟩,rfl⟩) (GaugeMiss.cauchy x)
  exact ⟨fun t g => (f t).1.mpr ((l t).mp g),fun t g => (f t).2.mpr ((r t).mp g)⟩

-- Constant primitive zero and constant graph one. The ordinary
-- window's lower test at zero passes, the primitive increment's fails.
theorem failure :
    lt lo hi ∧ DenseGauge.Dense (AffineGraph.graph 0 1) lo hi ∧ EndpointTest.Supplied P lo hi ∧
    Loose P (AffineGraph.graph 0 1) lo hi ∧ ¬GaugeOrdinary.Conclusion P (AffineGraph.graph 0 1) lo hi := by
  have e : lt lo hi := positive 0
  refine ⟨e,?_,fun x _ _ => GaugeMiss.supplied x,automatic,?_⟩
  · intro x y _ _ h
    obtain ⟨v,p⟩ := AffineGraph.supply 0 1 x
    exact ⟨x,refl _,weak h,v,AdjacentSplice.includes p⟩
  intro h
  have u := (RationalAnchor.affine_strict 0 1 (a:=lo) (b:=hi) (weak e) lo).1.mpr (positive 1)
  have v := (GaugeMiss.zero lo hi lo).1.mp ((h.2.2 lo).1.mp u)
  exact noLt (refl _) v

-- If the primitive output cut lacks either side, every positive-width
-- quotient family using its canonical name is empty. Even nonempty
-- derivative cuts cannot make these strict probe tests meaningful.
theorem empty_probes {H I V W : Value → Prop} {F : Value → Family}
    (r : Proper L U) (e : ¬Proper H I) :
    PrimitiveRate.Probe F a b (name L U) (name H I) L U V W := by
  have none {x n} (t : RelationalTail.Late (name H I) n x) : False := by
    obtain ⟨_,_,f,y,g,_⟩ := t
    exact e ⟨⟨_,f⟩,⟨y,g⟩⟩
  obtain ⟨⟨p,l⟩,⟨q,u⟩⟩ := r
  intro j k _ _
  refine ⟨p,q,l,u,?_,?_⟩
  · intro x _ _ _
    constructor <;> refine ⟨1,positive 0,0,?_⟩ <;>
      rintro v ⟨_,_,_,_,_,_,_,_,_,t,_⟩ <;> exact False.elim (none t)
  intro x _ _ _
  constructor <;> refine ⟨1,positive 0,0,?_⟩ <;>
    rintro v ⟨_,_,_,_,_,_,_,t,_⟩ <;> exact False.elim (none t)

-- At a rational coincidence, a supplied Cauchy primitive and the
-- two forward inclusion tests force both sides of its cut to exist.
theorem forced {H I : Value → Prop} {X : Family}
    (c : Core H I) (s : Supply X) (d : RelationalTail.Cauchy X)
    (f : ∀ p, H p → Lower X p) (g : ∀ q, I q → Upper X q) : Proper H I := by
  obtain ⟨⟨x,l⟩,⟨y,r⟩⟩ := CleanCut.inhabited s d
  obtain ⟨p,xp,lp⟩ := CleanCut.roundedL s d l
  obtain ⟨q,qy,rq⟩ := CleanCut.roundedU s d r
  exact ⟨⟨x,(c.locate x p xp).resolve_right (fun t => RelationalTail.disjoint s lp (g _ t))⟩,
    ⟨y,(c.locate q y qy).resolve_left (fun t => RelationalTail.disjoint s (f _ t) rq)⟩⟩

#print axioms empty_probes
#print axioms forced
#print axioms supply_iff
#print axioms bounded
#print axioms infinity
#print axioms automatic
#print axioms failure
end OutputAudit
