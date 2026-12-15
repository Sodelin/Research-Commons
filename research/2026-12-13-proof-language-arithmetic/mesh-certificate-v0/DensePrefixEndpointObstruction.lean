import DensePrefixes
import NaiveNamedDiagonal
import OrdinaryUnboundedPoint
set_option autoImplicit false
namespace DensePrefixEndpointObstruction
open ModulusZone (Value)
open CutAudit (lt)
open WindowSlope (le)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open RelationalTail (Supply Cauchy Late)
open NamedGraph (Agree constant)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open PointwiseReverseObstruction0910 (Zero)
variable {a b : Value}

def graph (b : Value) : RationalDensity.Graph := fun x v=>Same x b ∨ Zero x v

theorem sites (ab : lt a b) : DensePrefixes.DenseSites (fun x=>lt x b) a b := by
  intro t p q at' tb pt tq
  by_cases lb : t.v*b.d < b.v*t.d
  · exact ⟨t,at',tb,pt,tq,lb⟩
  have bt := order lb
  have ab' := TubePatch.smaller ab bt
  obtain ⟨v, av, pv, vt⟩ : ∃ v, le a v ∧ lt p v ∧ lt v t := by
    by_cases e : p.v*a.d<a.v*p.d
    · exact ⟨a,refl _,e,ab'⟩
    · obtain ⟨v,r,s⟩ := CutHost.dense (CutHost.embed.mpr pt)
      have q := CutHost.embed.mp r
      exact ⟨v,Spike.Stack.transV (order e) (weak q),q,CutHost.embed.mp s⟩
  exact ⟨v,av,Spike.Stack.transV (weak vt) tb,pv,TubePatch.smaller vt (weak tq),
    GaugeReplay.carryLt rfl (anti tb bt) vt⟩

private theorem zero_ready (xy : lt a b) : Integrates Zero a b := by
  have s := (OrdinaryTag.supply (G:=Zero)).mpr ⟨xy,fun x _ _ ax xb p q=>⟨x,atom 0,ax,xb,p,q,rfl⟩⟩
  have read {x y v : Value} {k : Int} (t : OrdinaryTag.Sum Zero k x y v) : Same v (atom 0) := by
    have e : v.v=0 := by
      induction t with
      | leaf _ _ _ _ tag =>
        unfold PointwiseReverseObstruction0910.Zero at tag
        rw [tag]
        exact Int.mul_zero _
      | join _ _ ih jh =>
        change _ * _ + _ * _ = 0
        rw [ih,jh,zeroTimes,zeroTimes,Int.add_zero]
    change v.v*1=0*v.d
    rw [e,zeroTimes,zeroTimes]
  have c : Cauchy (ordinary Zero a b) := by
    intro j hj
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,x⟩ ⟨_,_,y⟩ h
    exact noLt (refl _) (RelationalTail.pos hj (GaugeReplay.carrySep (read y) (read x) h))
  exact ⟨s,CleanCut.cut s c⟩

theorem interior_test : DensePrefixes.Tested (fun x=>lt x b) Zero (graph b) a b := by
  intro y ay yb before
  have z := zero_ready ay
  have lift0 {n : Nat} {v : Value} (p : Late (ordinary Zero a y) n v) :
      Late (ordinary (graph b) a y) n v := by
    obtain ⟨k,nk,s⟩ := p
    exact ⟨k,nk,LocalSeamCover.local_lift (fun _ _ _ _ v=>.inr v) s⟩
  have lift1 {n : Nat} {v : Value} (p : Late (ordinary (graph b) a y) n v) :
      Late (ordinary Zero a y) n v := by
    obtain ⟨k,nk,s⟩ := p
    refine ⟨k,nk,LocalSeamCover.local_lift (fun t v at' ty r=>r.elim (fun e=>?_ ) id) s⟩
    have t_b : lt t b := TubePatch.larger ty before
    have t_t : lt t t := GaugeReplay.carryLt rfl e.symm t_b
    exact False.elim (noLt (refl _) t_t)
  constructor <;> intro j hj <;> obtain ⟨n,p⟩ := MixedCriterion.law z.2 j hj
  · exact ⟨n,fun _ _ u v=>p _ _ u (lift1 v)⟩
  · exact ⟨n,fun _ _ u v=>p _ _ (lift1 u) v⟩

theorem missing_whole (ab : lt a b) :
    Integrates Zero a b ∧ DensePrefixes.DenseSites (fun x=>lt x b) a b ∧
      DensePrefixes.Tested (fun x=>lt x b) Zero (graph b) a b ∧
      Supply (ordinary (graph b) a b) ∧ ¬Integrates (graph b) a b := by
  have s := (OrdinaryTag.supply (G:=graph b)).mpr
    ⟨ab,fun x _ _ ax xb p q=>⟨x,atom 0,ax,xb,p,q,.inr rfl⟩⟩
  refine ⟨zero_ready ab,sites ab,interior_test,s,fun i=>?_⟩
  exact OrdinaryUnboundedPoint.no_cut (weak ab) (refl _) s
    (fun u=>let v : Value := ⟨u.v+u.d,u.d,u.pos⟩
      ; ⟨v,.inl rfl,by
        change u.v*u.d<(u.v+u.d)*u.d
        have h : u.v<u.v+u.d := by
          apply (gap _ _).mpr
          rw [Int.sub_eq_add_neg,comm u.v u.d,asc,PairArithmetic.inverse,Int.add_zero]
          exact u.pos
        rw [timesComm u.v,timesComm (u.v+u.d)]
        exact ltScale u.pos h⟩) i.2

#print axioms sites
#print axioms interior_test
#print axioms missing_whole
end DensePrefixEndpointObstruction
