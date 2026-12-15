import SpikeCalibration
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

namespace Fork
open CutHost (Same rat)
open Gap (classTag left right)
open OrientedCut (neg)

-- Distinct dense rational sites, stable even under recoding.
def field : Data := fun T Z =>
  (classTag 0 T ∧ Same Z left) ∨ (classTag 1 T ∧ Same Z right)

def flat (_ : Point) := guess left
def ramp (X : Point) := guess X

theorem copy (h : Same X Y) (k : Int) (e : classTag k X) : classTag k Y := by
  obtain ⟨z,g,a⟩ := e
  exact ⟨z,fun p => ⟨(h p).1.symm.trans (g p).1,(h p).2.symm.trans (g p).2⟩,a⟩

theorem unique (t : Same X Y) (l : field X A) (r : field Y B) : Same A B := by
  rcases l with ⟨e,v⟩|⟨e,v⟩ <;> rcases r with ⟨f,w⟩|⟨f,w⟩
  · exact fun p => ⟨(v p).1.trans (w p).1.symm,(v p).2.trans (w p).2.symm⟩
  · exact False.elim (Gap.disjoint (copy t _ e) f)
  · exact False.elim (Gap.disjoint f (copy t _ e))
  exact fun p => ⟨(v p).1.trans (w p).1.symm,(v p).2.trans (w p).2.symm⟩

theorem rich : Rich field left right := by
  intro p q a b c
  obtain ⟨T,s,t,e⟩ := Gap.dense (k:=0) (.inl rfl) a b c
  exact ⟨T,left,s,t,.inl ⟨e,identity _⟩⟩

theorem tag (a : ¬less A left) (b : ¬less right B) (o : less A B) (e : i=0 ∨ i=1) :
    ∃ T, Tagged A T B ∧ field T (rat (atom i)) := by
  obtain ⟨q,u,v⟩ := o
  obtain ⟨p,pq,l⟩ := A.core.right q u
  obtain ⟨T,w,z,j⟩ := Gap.dense e (passU a l) pq (passL b v)
  refine ⟨T,⟨fun _ e => CutAudit.down T.core (weak (CutAudit.separated A.core e l)) w,
    fun _ e => CutAudit.up T.core (weak (CutAudit.separated B.core v e)) z⟩,?_⟩
  rcases e with rfl|rfl
  · exact .inl ⟨j,identity _⟩
  exact .inr ⟨j,identity _⟩

theorem exact_rate (o : less A B) (l : Ready L) (r : Ready R)
    (d : ∀ n, Late (rate (guess A) L (guess B) R) n x) :
    Agree (rate (guess A) L (guess B) R) (guess (rat x)) := by
  have c := RateGate.quotient (RealGrid.ready A) l (RealGrid.ready B) r
    (RateMarkov.apart (RealGrid.supply A) (RealGrid.supply B) (.inl (WindowRate.wide o)))
  have s := RealGrid.ready (rat x)
  exact ⟨(cofinal_dom c s (fun n => ⟨x,x,d n,RealGrid.fixed _ _,refl _⟩)).bound,
         (cofinal_dom s c (fun n => ⟨x,x,RealGrid.fixed _ _,d n,refl _⟩)).bound⟩

theorem rates (o : less A B) :
    Agree (rate (guess A) (flat A) (guess B) (flat B)) (guess left) ∧
    Agree (rate (guess A) (ramp A) (guess B) (ramp B)) (guess right) := by
  have u := WindowRate.wide o
  have p (n : Nat) : ∃ x y, Late (guess A) n x ∧ Late (guess B) n y ∧
      ¬AdjacentSplice.Same x y := by
    obtain ⟨k,hk,i,d⟩ := u
    obtain ⟨x,a⟩ := RealGrid.supply A (n+i)
    obtain ⟨y,b⟩ := RealGrid.supply B (n+i)
    have z := RelationalTail.pos hk (d x y (lower_cutoff (Nat.le_add_left _ _) a)
      (lower_cutoff (Nat.le_add_left _ _) b))
    exact ⟨x,y,lower_cutoff (Nat.le_add_right _ _) a,lower_cutoff (Nat.le_add_right _ _) b,
      fun e => noLt (show y.v*x.d≤x.v*y.d from e ▸ refl _) z⟩
  constructor
  · apply exact_rate o (RealGrid.ready left) (RealGrid.ready left)
    intro n
    obtain ⟨x,y,a,b,v⟩ := p n
    refine SignedQuotient.late.mpr ⟨x,atom 0,y,atom 0,a,RealGrid.fixed _ _,b,RealGrid.fixed _ _,v,?_⟩
    dsimp only [AdjacentSplice.Same,area,atom,add,AdjacentSplice.plus,OrientedCut.neg]
    rw [timesComm _ 0,zeroTimes,zeroTimes,Int.neg_zero,zeroTimes,Int.add_zero,zeroTimes]
  apply exact_rate o (RealGrid.ready A) (RealGrid.ready B)
  intro n
  obtain ⟨x,y,a,b,v⟩ := p n
  refine SignedQuotient.late.mpr ⟨x,x,y,y,a,a,b,b,v,?_⟩
  dsimp only [AdjacentSplice.Same,area,atom,add,AdjacentSplice.plus,OrientedCut.neg,delta]
  rw [timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul,timesComm (-x.v),timesNeg,
    timesComm y.d x.v,Int.sub_eq_add_neg]

theorem both_laws : Uniform field flat left right ∧ Uniform field ramp left right := by
  constructor
  · intro k hk
    refine ⟨0,?_⟩
    intro A B a b o _
    obtain ⟨T,t,e⟩ := tag a b o (i:=0) (.inl rfl)
    exact ⟨T,left,t,e,NamedContinuity.close_of_agree (rates o).1 hk⟩
  intro k hk
  refine ⟨0,?_⟩
  intro A B a b o _
  obtain ⟨T,t,e⟩ := tag a b o (i:=1) (.inr rfl)
  exact ⟨T,right,t,e,NamedContinuity.close_of_agree (rates o).2 hk⟩

theorem fails : Supply (ordinary field left right) ∧ ¬RelationalTail.Cauchy (ordinary field left right) := by
  have o : less left right := CutHost.embed.mpr (show lt (atom 0) (atom 1) from positive 0)
  have s := available.mpr ⟨o,rich⟩
  refine ⟨s,?_⟩
  intro d
  have g := (both_laws.1.recover (fun _ _ _ => RealGrid.ready left) ⟨s,d⟩
    (fun t => CutHost.asymm t t) (fun t => CutHost.asymm t t) o).2
  have e := (both_laws.2.recover (fun A _ _ => RealGrid.ready A) ⟨s,d⟩
    (fun t => CutHost.asymm t t) (fun t => CutHost.asymm t t) o).2
  obtain ⟨n,h⟩ := (NamedGraph.trans s ⟨e.2,e.1⟩ g).1 1 (positive 0)
  exact h _ _ (PrimitiveIncrement.late.mpr ⟨atom 1,atom 0,RealGrid.fixed _ _,RealGrid.fixed _ _,rfl⟩)
    (PrimitiveIncrement.late.mpr ⟨atom 0,atom 0,RealGrid.fixed _ _,RealGrid.fixed _ _,rfl⟩)
    (show Sep 1 (add (atom 0) (neg (atom 0))) (add (atom 1) (neg (atom 0))) from refl 1)

#print axioms copy
#print axioms unique
#print axioms rich
#print axioms tag
#print axioms exact_rate
#print axioms rates
#print axioms both_laws
#print axioms fails
end Fork
end Secant
end Spike.Stack.Twin
