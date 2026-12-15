import OptionalReadout
import SeamSpike
import OrdinaryTag
set_option autoImplicit false
namespace SignedOptionalDecomposition
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (Sum ordinary)
open CutAudit (lt)
open WindowSlope (area)
open AdjacentSplice (Same same_trans delta)
open MovingWindow (atom)
open EndpointMotion (add)
open RelationalTail (Supply Cauchy)
open OrdinaryFreeSeam (Integrates)
open SignedOrderCore PairArithmetic
open Spike.Stack (assoc symV)

def nonnegative (G : Graph) : Graph := fun x y => G x y ∧ 0≤y.v
def nonpositive (G : Graph) : Graph := fun x y => G x y ∧ y.v≤0

private theorem zero_area (x y : Value) : Same (area x y (atom 0)) (atom 0) := by
  change delta y x * 0 * 1 = 0 * _
  rw [Int.mul_zero,zeroTimes,zeroTimes]

private theorem add_zero (x : Value) : Same (add x (atom 0)) x := by
  change (x.v*1+0*x.d)*x.d=x.v*(x.d*1)
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

private theorem rearrange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc a b _,←assoc b c d,symV b c,assoc c b d,←assoc a c _]

theorem split {G : Graph} {a b v : Value} {k : Int}
    (zero : ∀ x,G x (atom 0)) (m : Sum G k a b v) :
    ∃ x y, Sum (nonnegative G) k a b x ∧ Sum (nonpositive G) k a b y ∧ Same v (add x y) := by
  induction m with
  | @leaf x y t w p q r s g =>
    by_cases neg : w.v<0
    · refine ⟨_,_,.leaf p q r s ⟨zero _,refl _⟩,.leaf p q r s ⟨g,weak neg⟩,?_⟩
      rw [symV]
      exact same_trans (add_zero (area x y w)).symm
        (GaugeReplay.carryAdd rfl (zero_area x y).symm)
    · refine ⟨_,_,.leaf p q r s ⟨g,order neg⟩,.leaf p q r s ⟨zero _,refl _⟩,?_⟩
      exact same_trans (add_zero (area x y w)).symm
        (GaugeReplay.carryAdd rfl (zero_area x y).symm)
  | join _ _ p q =>
    obtain ⟨x,y,a,b,h⟩ := p
    obtain ⟨z,w,c,d,t⟩ := q
    exact ⟨_,_,.join a c,.join b d,rearrange x y z w ▸ GaugeReplay.carryAdd h t⟩

theorem exact {G : Graph} {a b : Value} (ab : lt a b) (zero : ∀ x,G x (atom 0)) :
    Integrates G a b ↔ Integrates (nonnegative G) a b ∧ Integrates (nonpositive G) a b := by
  constructor
  · intro h
    have hp := OptionalReadout.restrict_options ab (H:=nonnegative G)
      (fun x=>⟨zero x,refl _⟩) (fun _ _ e=>e.1) h.2
    have hn := OptionalReadout.restrict_options ab (H:=nonpositive G)
      (fun x=>⟨zero x,refl _⟩) (fun _ _ e=>e.1) h.2
    exact ⟨⟨OptionalReadout.anchor_supplies (OptionalReadout.ordinary_anchor ab
      (fun x=>⟨zero x,refl _⟩)),hp.1⟩,⟨OptionalReadout.anchor_supplies
        (OptionalReadout.ordinary_anchor ab (fun x=>⟨zero x,refl _⟩)),hn.1⟩⟩
  rintro ⟨hp,hn⟩
  have supply := OptionalReadout.anchor_supplies (OptionalReadout.ordinary_anchor ab zero)
  have link : SegmentMesh.Link (ordinary G a b)
      (PiecewiseMesh.pair (ordinary (nonnegative G) a b) (ordinary (nonpositive G) a b)) := by
    rintro n z ⟨i,hi,m⟩
    obtain ⟨x,y,p,q,e⟩ := split zero m
    exact ⟨_,PiecewiseMesh.assemble ⟨i,hi,p⟩ ⟨i,hi,q⟩,e⟩
  have c := PiecewiseMesh.close (MixedCriterion.law hp.2) (MixedCriterion.law hn.2)
  exact ⟨supply,CleanCut.cut supply (SeamSpike.squeeze supply c link).1⟩

#print axioms split
#print axioms exact
end SignedOptionalDecomposition
