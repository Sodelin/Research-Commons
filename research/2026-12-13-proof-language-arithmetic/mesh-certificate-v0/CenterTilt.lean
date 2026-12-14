import AnchoredMean
import WidthCancel
set_option autoImplicit false
namespace CenterTilt
open ModulusZone (Value)
open AdjacentSplice (delta)
open RelationalTail (Family Late Supply Below Sep Cauchy Lower Upper lower_cutoff)
open SignedOrderCore PairArithmetic
open WindowSlope (area le)
open CutAudit (lt Core)
open AnchoredMean (Up Rise tilted tilt)
open NamedGraph (constant)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg reverse)
open ReverseLocal (atPoint)

variable {X Y F G T V : Family} {k : Int} {l u x y f g a b : Value} {P : Value → Family}

private theorem exchange (a b c d : Int) :
    (a-b)-(c-d)=(a-c)-(b-d) := by
  rw [Int.sub_eq_add_neg (a:=a-b),Int.sub_eq_add_neg (a:=a-c),diff,diff,
    Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,
    shuffle,shuffle a (-c),comm (-b) (-c)]

private theorem gap_id (x y f g l : Value) :
    (tilt y l g).v*(tilt x l f).d - (tilt x l f).v*(tilt y l g).d =
    l.d*((add g (neg f)).v*(area x y l).d - (area x y l).v*(add g (neg f)).d) := by
  dsimp only [tilt,add,AdjacentSplice.plus,OrientedCut.neg,area,delta]
  rw [timesComm (-f.v), timesNeg, timesComm g.d f.v,←Int.sub_eq_add_neg,
    subTimes,subTimes,exchange]
  apply anti <;> simp only [timesSub,subTimes,slide,timesComm,switch] <;> exact refl _

theorem left_iff :
    Sep k (tilt x l f) (tilt y l g) ↔ Sep k (area x y l) (add g (neg f)) := by
  have e : (tilt x l f).d*(tilt y l g).d=l.d*((area x y l).d*(add g (neg f)).d) := by
    dsimp only [tilt,area,add,AdjacentSplice.plus,OrientedCut.neg]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  unfold RelationalTail.Sep
  rw [e,gap_id,switch k l.d]
  exact ⟨unscale l.pos,scale l.pos⟩

theorem right_iff :
    Sep k (tilt y l g) (tilt x l f) ↔ Sep k (add g (neg f)) (area x y l) := by
  have e : (tilt y l g).d*(tilt x l f).d=l.d*((add g (neg f)).d*(area x y l).d) := by
    dsimp only [tilt,area,add,AdjacentSplice.plus,OrientedCut.neg]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  unfold RelationalTail.Sep
  rw [e,←diff ((tilt x l f).v*(tilt y l g).d),gap_id,←timesNeg,diff,switch k l.d]
  exact ⟨unscale l.pos,scale l.pos⟩
#print axioms left_iff
#print axioms right_iff

/-- At coincidence only weak order is meaningful. Strict order applies
    exactly when the rational endpoint is separated from the center. -/
def Bound (s : Prop) (A B : Family) := Below A B ∧ (s → Up A B)

def Bracket (s : Prop) (X F Y G : Family) (l u : Value) :=
  Bound s (WidthCancel.scaled X Y (constant l)) (difference G F) ∧
  Bound s (difference G F) (WidthCancel.scaled X Y (constant u))

def Reads (T X F : Family) (l : Value) := ∀ n z, Late T n z →
  ∃ x f, Late X n x ∧ Late F n f ∧ z=tilt x l f

def center (X F : Family) (l : Value) : Family := fun i z =>
  ∃ x f, Late X i x ∧ Late F i f ∧ z=tilt x l f

theorem middle (X F : Family) (l : Value) : Reads (center X F l) X F l := by
  rintro n z ⟨m,h,x,f,p,q,rfl⟩
  exact ⟨x,f,lower_cutoff h p,lower_cutoff h q,rfl⟩

theorem supplied (sx : Supply X) (sf : Supply F) (l : Value) : Supply (center X F l) := by
  intro n
  obtain ⟨x,p⟩ := sx n
  obtain ⟨f,q⟩ := sf n
  exact ⟨_,n,Nat.le_refl _,x,f,p,q,rfl⟩

theorem edge (P : Value → Family) (x l : Value) :
    Reads (tilted P l x) (constant x) (atPoint P x) l := by
  rintro n z ⟨m,h,f,p,rfl⟩
  exact ⟨x,f,⟨n,Nat.le_refl _,rfl⟩,⟨m,h,p⟩,rfl⟩

private theorem scale_read {n : Nat} (p : Late X n x) (r : Late Y n y) :
    Late (WidthCancel.scaled X Y (constant l)) n (area x y l) :=
  ⟨n,Nat.le_refl _,x,y,l,p,r,⟨n,Nat.le_refl _,rfl⟩,rfl⟩

private theorem diff_read {n : Nat} (q : Late F n f) (v : Late G n g) :
    Late (difference G F) n (add g (neg f)) :=
  PrimitiveIncrement.late.mpr ⟨g,f,v,q,rfl⟩

theorem lower {s : Prop} (h : Bracket s X F Y G l u)
    (a : Reads T X F l) (b : Reads V Y G l) : Bound s T V := by
  constructor
  · intro j hj
    obtain ⟨n,t⟩ := h.1.1 j hj
    refine ⟨n,?_⟩
    intro w z hw hz e
    obtain ⟨x,f,p,q,rfl⟩ := a _ _ hw
    obtain ⟨y,g,r,v,rfl⟩ := b _ _ hz
    exact t _ _ (scale_read p r) (diff_read q v) (right_iff.mp e)
  intro e
  obtain ⟨j,hj,n,t⟩ := h.1.2 e
  refine ⟨j,hj,n,?_⟩
  intro w z hw hz
  obtain ⟨x,f,p,q,rfl⟩ := a _ _ hw
  obtain ⟨y,g,r,v,rfl⟩ := b _ _ hz
  exact left_iff.mpr (t _ _ (scale_read p r) (diff_read q v))

theorem upper {s : Prop} (h : Bracket s X F Y G l u)
    (a : Reads T X F u) (b : Reads V Y G u) : Bound s (reverse T) (reverse V) := by
  constructor
  · intro j hj
    obtain ⟨n,t⟩ := h.2.1 j hj
    refine ⟨n,?_⟩
    intro w z hw hz e
    obtain ⟨_,v₁,rfl⟩ := OrientedCut.late.mp hw
    obtain ⟨_,v₂,rfl⟩ := OrientedCut.late.mp hz
    obtain ⟨x,f,p,q,rfl⟩ := a _ _ v₁
    obtain ⟨y,g,r,v,rfl⟩ := b _ _ v₂
    exact t _ _ (diff_read q v) (scale_read p r) (left_iff.mp (OrientedCut.reflected.mp e))
  intro e
  obtain ⟨j,hj,n,t⟩ := h.2.2 e
  refine ⟨j,hj,n,?_⟩
  intro w z hw hz
  obtain ⟨_,v₁,rfl⟩ := OrientedCut.late.mp hw
  obtain ⟨_,v₂,rfl⟩ := OrientedCut.late.mp hz
  obtain ⟨x,f,p,q,rfl⟩ := a _ _ v₁
  obtain ⟨y,g,r,v,rfl⟩ := b _ _ v₂
  exact OrientedCut.reflected.mpr (right_iff.mpr (t _ _ (diff_read q v) (scale_read p r)))

#print axioms lower
#print axioms upper

/-- Each completed center has a supplied Cauchy abscissa and primitive
    value. No synchronized approximants; no pair of moving secants. -/
def Test (P : Value → Family) (a b l u : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q X M, L p ∧ U q ∧ Supply X ∧ Cauchy X ∧
      (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧ Supply M ∧ Cauchy M ∧
      (∀ x, le a x → lt p x → ¬U x →
          Bracket (L x) (constant x) (atPoint P x) X M l u) ∧
      (∀ y, le y b → lt y q → ¬L y →
          Bracket (U y) X M (constant y) (atPoint P y) l u)

theorem rise (h : Test P a b l u) :
    Rise (tilted P l) a b ∧ Rise (fun z => reverse (tilted P u z)) a b := by
  constructor
  · intro L U c s t
    obtain ⟨p,q,X,M,f,g,sx,_,_,sm,_,A,B⟩ := h L U c s t
    exact ⟨p,q,_,f,g,supplied sx sm l,
      fun x ax px nx => lower (A x ax px nx) (edge P x l) (middle X M l),
      fun y yb yq ny => lower (B y yb yq ny) (middle X M l) (edge P y l)⟩
  intro L U c s t
  obtain ⟨p,q,X,M,f,g,sx,_,_,sm,_,A,B⟩ := h L U c s t
  exact ⟨p,q,_,f,g,OrientedCut.supply (supplied sx sm u),
    fun x ax px nx => upper (A x ax px nx) (edge P x u) (middle X M u),
    fun y yb yq ny => upper (B y yb yq ny) (middle X M u) (edge P y u)⟩

def Charts (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ L U, Core L U →
    (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q l u, L p ∧ U q ∧ ¬Sep j l u ∧
      (∀ x y, le a x → le x b → lt p x → lt x q →
        AdjacentSplice.Sat G x y → le l y ∧ le y u) ∧
      ∀ x y, le a x → le y b → lt x y → lt p x → lt y q →
        Test P x y l u

variable {H : Value → Value → Prop}
theorem anchored (h : Charts P H a b) : AnchoredMean.Anchored P H a b := by
  intro j hj L U c s t
  obtain ⟨p,q,l,u,f,g,w,v,r⟩ := h j hj L U c s t
  exact ⟨p,q,l,u,f,g,w,v,fun x y ax yb xy px yq => rise (r x y ax yb xy px yq)⟩

theorem common (h : Charts P H a b) (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → GaugeBar.Bar x y) :
    SecantBand.Common P H a b := AnchoredMean.common (anchored h) s bars

#print axioms rise
#print axioms anchored
#print axioms common
end CenterTilt
