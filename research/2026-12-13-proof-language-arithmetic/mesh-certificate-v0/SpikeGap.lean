import SpikeSignedLinear
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

namespace Gap

-- For p=a/b < q=c/d inside (0,1), pick (2ad+1)/(2bd+k).
-- k=0 and k=1 give disjoint dense sets, even after arbitrary recoding.
def classTag (k : Int) (T : Point) :=
  ∃ z : Value, CutHost.Same T (rat z) ∧ ∃ a b : Int, z.v=2*a+1 ∧ z.d=2*b+k

def sample (k : Int) : Data :=
  fun T Z => classTag k T ∧ CutHost.Same Z (rat (atom 0))

private theorem shiftStrict {a b : Int} (h : a<b) (c : Int) : c+a<c+b := by
  have t := orderJoin (refl c) h
  rw [←asc] at t
  exact t

private theorem plus_pos {k : Int} (h : 0<k) (g : 0≤j) : 0<k+j := by
  have t := orderJoin (refl k) g
  rw [Int.add_zero] at t
  exact tri h t

private theorem gap2 {a b : Int} (h : a<b) : 2*a+1 < 2*b := by
  have z := scale (positive 1) h
  change (2:Int)*(a+1) ≤ 2*b at z
  rw [distribute,timesComm _ 1,Int.one_mul] at z
  exact tri (shiftStrict (show (1:Int)<2 from by decide) (2*a)) z

theorem dense (hk : k=0 ∨ k=1) (l : lt (atom 0) p) (h : lt p q) (r : lt q (atom 1)) :
    ∃ T, T.L p ∧ T.U q ∧ classTag k T := by
  have pv : 0<p.v := by
    dsimp only [lt,atom] at l
    rw [zeroTimes,timesComm _ 1,Int.one_mul] at l
    exact l
  have qv : 0<q.v := by
    apply reflectPos p.pos
    rw [timesComm]
    exact tri (mulPos pv q.pos) (weak h)
  have pb : p.v<p.d := by
    have b := CutAudit.down (rat (atom 1)).core (weak h) r
    change p.v*1 < 1*p.d at b
    rw [timesComm _ 1,Int.one_mul,Int.one_mul] at b
    exact b
  have nn : 0≤k := hk.elim (fun e => e.symm ▸ refl 0) (fun e => e.symm ▸ weak (positive 0))
  let z : Value := ⟨2*(p.v*q.d)+1,2*(p.d*q.d)+k,plus_pos (mulPos (positive 1) (mulPos p.pos q.pos)) nn⟩
  refine ⟨rat z,?_,?_,z,fun _ => ⟨Iff.rfl,Iff.rfl⟩,p.v*q.d,p.d*q.d,rfl,rfl⟩
  · have pk : p.v*k < p.d := by
      rcases hk with rfl|rfl
      · rw [timesComm,zeroTimes]; exact p.pos
      rw [timesComm,Int.one_mul]; exact pb
    change p.v*(2*(p.d*q.d)+k)<(2*(p.v*q.d)+1)*p.d
    rw [distribute,distributeLeft,Int.one_mul,switch p.v 2,switch p.v p.d,
      timesComm (2*_) p.d,switch p.d 2]
    exact shiftStrict pk _
  have t := ltScale q.pos (gap2 h)
  have n := scale qv nn
  rw [Int.mul_zero] at n
  have i := orderJoin (refl (q.d*(2*(q.v*p.d)))) n
  rw [Int.add_zero] at i
  have y := tri t i
  change (2*(p.v*q.d)+1)*q.d < q.v*(2*(p.d*q.d)+k)
  rw [timesComm _ q.d,distribute q.v,switch q.v 2,timesComm p.d q.d,switch q.v q.d,←switch q.d 2]
  exact y

private theorem even_odd (a b : Int) : 2*a≠2*b+1 := by
  intro h
  by_cases t : b<a
  · have e := gap2 t
    rw [h] at e
    exact noLt (refl _) e
  have q := scale (show (0:Int)<2 from positive 1) (order t)
  rw [h] at q
  exact noLt q (refl _)

theorem disjoint (i : classTag 0 T) (j : classTag 1 T) : False := by
  obtain ⟨x,p,a,b,s,e⟩ := i
  obtain ⟨y,q,c,d,g,h⟩ := j
  have eq : x.v*y.d = y.v*x.d := by
    apply anti
    · apply order
      intro h
      exact noLt (refl _) ((q _).1.mp ((p _).1.mpr h))
    apply order
    intro h
    exact noLt (refl _) ((p _).1.mp ((q _).1.mpr h))
  rw [e,Int.add_zero,switch y.v 2,h,distribute x.v,timesComm x.v 1,Int.one_mul,
    switch x.v 2,s,←asc,←distribute] at eq
  exact even_odd _ _ eq.symm


def left := rat (atom 0)
def right := rat (atom 1)

theorem marginal (hk : k=0 ∨ k=1) :
    Ready (ordinary (sample k) left right) ∧
    RationalAnchor.At (ordinary (sample k) left right) (atom 0) := by
  have h : Common (sample k) (sample k) left right := by
    intro p q l t r
    obtain ⟨T,f,g,a⟩ := dense hk l t r
    have e : ∃ Z, sample k T Z := ⟨rat (atom 0),a,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
    exact ⟨T,f,g,e,e⟩
  have t := joint (joint_supply.mpr ⟨CutHost.embed.mpr (show lt (atom 0) (atom 1) from positive 0),h⟩)
  apply Spike.vanishes (fun _ _ v => .inl v.2)
  intro n
  obtain ⟨x,_,u,_⟩ := t n
  exact ⟨x,u⟩

theorem no_mesh (k : Int) (X Y : Point) (S : Family) :
    ¬ Mesh (superpose (sample 0) (sample 1)) k X Y S := by
  intro h
  induction h with
  | leaf _ _ _ t =>
    obtain ⟨_,_,u,v,_⟩ := t
    exact disjoint u.1 v.1
  | join _ _ i _ => exact i

theorem obstruction :
    Ready (ordinary (sample 0) left right) ∧
    Ready (ordinary (sample 1) left right) ∧
    ¬ Supply (ordinary (superpose (sample 0) (sample 1)) left right) := by
  refine ⟨(marginal (.inl rfl)).1,(marginal (.inr rfl)).1,?_⟩
  intro f
  obtain ⟨_,_,_,_,h,_⟩ := f 0
  exact no_mesh _ _ _ _ h

#print axioms dense
#print axioms disjoint
#print axioms marginal
#print axioms no_mesh
#print axioms obstruction
end Gap
end Spike.Stack
