import CompoundingEuler0400
set_option autoImplicit false
namespace CoefficientPole.EulerCompoundEnclosure0415
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le area)
open EndpointMotion (add)
open RelationalTail (Late Lower Upper lower_cutoff)
open NamedGraph (Agree)
open LogPositivity0335 (interval)
open RationalProgram (inv)
open PiecewiseMesh (pair)
open SignedOrderCore (weak)
open CompoundingHeight0400 (compound)
open DeductiveEuler0340 (e)
open CompoundingPowers0400 (weight powerLog)
open CompletedAffineMeshScale0300 (scale scaleLate)
open CompoundingRectangle0400 (step stepHigh sampleCaps)

private theorem swap (x y : Value) : AdjacentSplice.Same (add x y) (add y x) := by
  simp only [AdjacentSplice.Same,add,AdjacentSplice.plus,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_comm]

private theorem plusLe {x y z w : Value} (A : le x y) (B : le z w) : le (add x z) (add y w) := by
  have L := GaugeReplay.carryLe (swap z x) (swap z y) (Spike.Stack.monotone z A)
  exact Spike.Stack.transV L (Spike.Stack.monotone y B)

def radius (m : Nat) : Value :=
  ⟨3,Int.ofNat (m+1)+1,Int.add_pos (SignedOrderCore.positive m) (by decide)⟩

def upper (m : Nat) : Value := add (compound m) (radius m)

private theorem compoundHigh (m : Nat) : lt (atom 1) (compound m) :=
  CompoundingPowers0400.aboveOne (stepHigh _ (SignedOrderCore.positive m)) m

private theorem ltRight (m : Nat) : lt (compound m) (upper m) := by
  let p := compound m
  let r := radius m
  change p.v*(p.d*r.d)<(p.v*r.d+3*p.d)*p.d
  rw [Int.add_mul,Int.mul_right_comm p.v r.d,Int.mul_assoc p.v]
  have D : 0<3*p.d*p.d := Int.mul_pos (Int.mul_pos (by decide) p.pos) p.pos
  omega

theorem lower (m : Nat) : ¬CutHost.less e (CutHost.rat (compound m)) := by
  intro H
  have E := (DeductiveEuler0340.rationalAbove (compoundHigh m)).mp H
  let N := Int.ofNat (m+1)
  have P : 0<N := SignedOrderCore.positive m
  have A := powerLog (stepHigh N P) m
  have Q := (ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) (compoundHigh m)).1
  obtain ⟨j,J,i,I⟩ := RelationalTail.lower_transfer Q A.2 E
  have U := (ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) (stepHigh N P)).1
  obtain ⟨w,W⟩ := U i
  have SW : Late (scale (weight m) (interval (atom 1) (step N P))) i (RealLinear.mul (atom N) w) :=
    scaleLate.mpr ⟨w,W,rfl⟩
  have F := RelationalTail.pos J (I _ SW)
  exact Int.not_lt.mpr (sampleCaps P W).2 F

private theorem strictHeight (m : Nat) {q : Value} (H : lt (upper m) q) :
    lt (atom 1) (add (⟨Int.ofNat (m+1),Int.ofNat (m+1)+1,(radius m).pos⟩ : Value)
      (area (compound m) q (inv (atom 3)))) := by
  let p := compound m
  let n := Int.ofNat (m+1)
  let d := q.d*p.d
  let v := q.v*p.d-p.v*q.d
  change (p.v*(n+1)+3*p.d)*q.d < q.v*(p.d*(n+1)) at H
  have B : 3*d<(n+1)*v := by
    simp only [d,v,Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at H ⊢
    simp only [Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at H ⊢
    omega
  rw [ReciprocalOrder0330.invPos (show 0<(atom 3).v by decide)]
  change 1*((n+1)*(d*3)) < (n*(d*3)+(v*1)*(n+1))*1
  simp only [Int.one_mul,Int.mul_one,Int.add_mul,Int.mul_comm _ (v),Int.mul_assoc]
  rw [Int.mul_comm d 3,Int.mul_comm v (n+1)]
  exact Int.add_lt_add_left B _

private theorem sep {x y : Value} (H : lt x y) :
    RelationalTail.Sep (x.d*y.d) x y := by
  have P : 1≤y.v*x.d-x.v*y.d := (SignedOrderCore.gap _ _).mp H
  simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left P (weak (Int.mul_pos x.pos y.pos))

theorem upperCut (m : Nat) {q : Value} (E : e.L q) : le q (upper m) := by
  apply Int.le_of_not_gt
  intro H
  let p := compound m
  let n := Int.ofNat (m+1)
  have NP : 0<n := SignedOrderCore.positive m
  have O : 0<(atom 1).v := by decide
  have P := compoundHigh m
  have PQ := TubePatch.smaller (ltRight m) (weak H)
  have Q := TubePatch.smaller P (weak PQ)
  have Q3 := CutAudit.separated e.core E (CutHost.right.mp DeductiveEuler0340.twoThree.2)
  let F := scale (weight m) (interval (atom 1) (step n NP))
  let G := interval p q
  let D : Value := add (⟨n,n+1,(radius m).pos⟩ : Value) (area p q (inv (atom 3)))
  have CS := ReciprocalIntegrable0335.ready O (stepHigh n NP)
  have CP := ReciprocalIntegrable0335.ready O P
  have CG := ReciprocalIntegrable0335.ready (ReciprocalOrder0330.pointPositive O (weak P)) PQ
  have FS := (CompletedAffineMeshScale0300.complete (weight m) CS.1 CS.2).1
  have AS := PiecewiseMesh.supply.mpr ⟨FS,CG.1⟩
  have T : Agree (pair F G) (interval (atom 1) q) := by
    have A := DirectedWindowCalculus.pair_agree (powerLog (stepHigh n NP) m) (show Agree G G from ⟨CG.2,CG.2⟩)
    exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨CP.1,CG.1⟩) A
      (LogPositivity0335.cocycle O P PQ).1
  have B : Lower (pair F G) (atom 1) := by
    have C := strictHeight m H
    refine ⟨_,Int.mul_pos (atom 1).pos D.pos,0,?_⟩
    intro w W
    obtain ⟨i,I,b,c,B,C0,rfl⟩ := W
    obtain ⟨v,V,rfl⟩ := scaleLate.mp B
    have R := (sampleCaps NP V).1
    have U := (LogUniformSlope0340.bounds O (weak P) PQ (weak Q3) C0).1
    exact CutMesh.right (Int.mul_pos (atom 1).pos D.pos) (plusLe R U) (sep C)
  have L := RelationalTail.lower_transfer AS T.1 B
  have U := (DeductiveEuler0340.rationalBelow Q).mp (CutHost.left.mpr E)
  exact RelationalTail.disjoint (ReciprocalIntegrable0335.ready O Q).1 L U

/-- Weak completed enclosure: the finite compound is at most e, and e
    is at most the compound plus 3/(n+1), n=m+1. The proof uses only
    actual reciprocal-log meshes, the finite multiplication identity,
    and the constructed inverse height-one cuts. -/
theorem enclosure (m : Nat) :
    ¬CutHost.less e (CutHost.rat (compound m)) ∧ ¬CutHost.less (CutHost.rat (upper m)) e := by
  refine ⟨lower m,?_⟩
  intro H
  obtain ⟨q,Q,E⟩ := e.core.left _ (CutHost.left.mp H)
  exact Int.not_lt.mpr (upperCut m E) Q

theorem strictLower (m : Nat) {p : Value} (H : lt p (compound m)) : e.L p :=
  (e.core.locate _ _ H).resolve_right (fun U => lower m (CutHost.right.mpr U))

theorem strictUpper (m : Nat) {q : Value} (H : lt (upper m) q) : e.U q :=
  (e.core.locate _ _ H).resolve_left (fun L => (enclosure m).2 (CutHost.left.mpr L))

#print axioms enclosure
end CoefficientPole.EulerCompoundEnclosure0415

