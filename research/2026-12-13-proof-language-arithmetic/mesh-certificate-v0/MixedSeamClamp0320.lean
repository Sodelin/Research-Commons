import NonlinearTaggedPush0305
set_option autoImplicit false
namespace CoefficientPole.MixedSeamClamp0320
open ModulusZone (Value)
open MovingWindow (Near)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open RelationalTail (Sep)
open GaugeLedger (unit)
open OptionalTailBudget (AbsAtMost)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryLe carryAdd)
open MixedMesh (Read Spot)
open FreeSeam (Block glue)
open StepMesh (Grid ordered)

private theorem nearAbs {e : Int} (E : 0<e) {u v : Value} (B : Near e u v) :
    AbsAtMost (unit E) (add u (neg v)) := by
  obtain ⟨F,G⟩ := B
  have L := Int.le_of_lt (Int.lt_of_not_ge G)
  have R := Int.le_of_lt (Int.lt_of_not_ge F)
  change e*(u.v*v.d-v.v*u.d)≤v.d*u.d at L
  change e*(v.v*u.d-u.v*v.d)≤u.d*v.d at R
  constructor
  · change (u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul]
    simpa only [Int.mul_comm] using L
  · change -(u.v*v.d+ -v.v*u.d)*e≤1*(u.d*v.d)
    rw [show -v.v*u.d= -(v.v*u.d) from Int.neg_mul ..,←Int.sub_eq_add_neg,Int.neg_sub,Int.one_mul]
    simpa only [Int.mul_comm] using R

private theorem scaleLe {y z u v : Value} (YZ : le y z) (UV : le u v) :
    le (area y z u) (area y z v) := by
  let d := AdjacentSplice.delta z y
  have W : 0≤d := Int.sub_nonneg_of_le YZ
  have P := Int.mul_le_mul_of_nonneg_left UV
    (Int.mul_nonneg W (Int.le_of_lt (Int.mul_pos z.pos y.pos)))
  change d*u.v*((z.d*y.d)*v.d)≤d*v.v*((z.d*y.d)*u.d)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using P

private theorem absRecode {u v z w : Value} (E : Same u v) (R : Same z w)
    (A : AbsAtMost z u) : AbsAtMost w v :=
  ⟨carryLe E R A.1,carryLe (WindowPacket.neg_same E) R A.2⟩

private theorem areaNeg (y z v : Value) : Same (area y z (neg v)) (neg (area y z v)) := by
  simp only [Same,area,neg,Int.mul_neg,Int.neg_mul]

private theorem cellAbs {y z u v : Value} {e : Int} (YZ : le y z) (E : 0<e)
    (H : Near e u v) :
    AbsAtMost (area y z (unit E)) (add (area y z u) (neg (area y z v))) := by
  let w := add u (neg v)
  have P := nearAbs E H
  exact absRecode (same_trans (GaugeLedger.linear y z u (neg v)) (carryAdd rfl (areaNeg ..))) rfl
    ⟨scaleLe YZ P.1,carryLe (areaNeg ..) rfl (scaleLe YZ P.2)⟩

private theorem combineAbs {u z v p q l r : Value} {e : Int} (E : 0<e)
    (L : AbsAtMost (area u z (unit E)) (add p (neg l)))
    (R : AbsAtMost (area z v (unit E)) (add q (neg r))) :
    AbsAtMost (area u v (unit E)) (add (add p q) (neg (add l r))) := by
  have C : Same (add (add p (neg l)) (add q (neg r))) (add (add p q) (neg (add l r))) := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.neg_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact absRecode C (GaugeLedger.telescope u z v (unit E)) (OptionalTailBudget.abs_add L R)

/-- Keep a mixed mesh's exact grid while replacing tags. Any leaf-level
    retag certificate is permitted; the accumulated error scales with
    interval width rather than the number of changed tags. -/
theorem retag {G H : Value → Value → Prop} {a b c d u v w : Value}
    {k e : Int} {g : Grid k u v} (E : 0<e) (B : Read G a b g w)
    (C : ∀ x y p, le u x → le y v → le x y → Spot G a b k x y p →
      ∃ q, Spot H c d k x y q ∧ Near e p q) :
    ∃ z, Read H c d g z ∧ AbsAtMost (area u v (unit E)) (add w (neg z)) := by
  induction B with
  | @leaf x y p XY _ T =>
    obtain ⟨q,Q,N⟩ := C x y p (Int.le_refl _) (Int.le_refl _) XY T
    exact ⟨_,.leaf Q,cellAbs XY E N⟩
  | @join x y z p q g h _ _ IL IR =>
    obtain ⟨l,L,A⟩ := IL (fun u v w XU VY UV S => C u v w XU (Spike.Stack.transV VY (ordered h)) UV S)
    obtain ⟨r,R,B⟩ := IR (fun u v w YU VZ UV S => C u v w (Spike.Stack.transV (ordered g) YU) VZ UV S)
    exact ⟨add l r,.join L R,combineAbs E A B⟩

def LeftCross (G H : Value → Value → Prop) (z : Value) (k e : Int) : Prop :=
  ∀ t w, le z t → Near k z t → H t w → ∃ g, G z g ∧ Near e w g

def RightCross (G H : Value → Value → Prop) (z : Value) (k e : Int) : Prop :=
  ∀ t w, le t z → Near k z t → G t w → ∃ h, H z h ∧ Near e w h

private theorem leftSpot {G H : Value → Value → Prop} {a b z u v w : Value} {k e : Int}
    (K : 0<k) (E : 0<e) (AZ : le a z) (VZ : le v z) (UV : le u v)
    (Cross : LeftCross G H z k e)
    (W : Spot (glue z G H) a b k u v w) :
    ∃ q, Spot G a z k u v q ∧ Near e w q := by
  obtain ⟨t,AT,TB,Gt,N⟩ := W
  rcases Gt with ⟨TZ,Gt⟩|⟨ZT,Ht⟩
  · exact ⟨w,⟨t,AT,TZ,Gt,N⟩,CanonicalSecant.same_near E rfl⟩
  · have UZ := Spike.Stack.transV UV VZ
    have U := N u (Int.le_refl _) UV
    have S : Near k z t :=
      ⟨fun A => U.1 (CutMesh.left K UZ A),fun A => Int.not_le_of_gt (RelationalTail.pos K A) ZT⟩
    obtain ⟨q,Q,J⟩ := Cross t w ZT S Ht
    refine ⟨q,⟨z,AZ,Int.le_refl _,Q,fun p UP PV => ?_⟩,J⟩
    exact ⟨fun A => (N p UP PV).1 (CutMesh.right K ZT A),
      fun A => Int.not_le_of_gt (RelationalTail.pos K A) (Spike.Stack.transV PV VZ)⟩

private theorem rightSpot {G H : Value → Value → Prop} {a b z u v w : Value} {k e : Int}
    (K : 0<k) (E : 0<e) (ZB : le z b) (ZU : le z u) (UV : le u v)
    (Cross : RightCross G H z k e)
    (W : Spot (glue z G H) a b k u v w) :
    ∃ q, Spot H z b k u v q ∧ Near e w q := by
  obtain ⟨t,AT,TB,Gt,N⟩ := W
  rcases Gt with ⟨TZ,Gt⟩|⟨ZT,Ht⟩
  · have VZ := Spike.Stack.transV ZU UV
    have V := N v UV (Int.le_refl _)
    have S : Near k z t :=
      ⟨fun A => Int.not_le_of_gt (RelationalTail.pos K A) TZ,fun A => V.2 (CutMesh.right K VZ A)⟩
    obtain ⟨q,Q,J⟩ := Cross t w TZ S Gt
    refine ⟨q,⟨z,Int.le_refl _,ZB,Q,fun p UP PV => ?_⟩,J⟩
    exact ⟨fun A => Int.not_le_of_gt (RelationalTail.pos K A) (Spike.Stack.transV ZU UP),
      fun A => (N p UP PV).2 (CutMesh.left K TZ A)⟩
  · exact ⟨w,⟨t,ZT,TB,Ht,N⟩,CanonicalSecant.same_near E rfl⟩

/-- Cut at the given seam, keep the leaves of the cut grids, and clamp
    only tags from the wrong side. No strip is refilled. -/
theorem split {G H : Value → Value → Prop} {a b z u v w : Value} {k e : Int}
    (K : 0<k) (E : 0<e) (L : LeftCross G H z k e) (R : RightCross G H z k e)
    (AZ : le a z) (ZB : le z b) (U : le u z) (V : le z v)
    (B : Block (glue z G H) a b k u v w) :
    ∃ l r, Block G a z k u z l ∧ Block H z b k z v r ∧
      AbsAtMost (area u v (unit E)) (add w (neg (add l r))) := by
  obtain ⟨p,q,⟨gl,RL⟩,⟨gr,RR⟩,A,C⟩ := FreeSeam.divide K B U V
  have EQ : Same (add p q) w := Int.le_antisymm A C
  obtain ⟨l,L',LE⟩ := retag E RL (fun _ _ _ _ h i T => leftSpot K E AZ h i L T)
  obtain ⟨r,R',RE⟩ := retag E RR (fun _ _ _ h _ i T => rightSpot K E ZB h i R T)
  exact ⟨l,r,⟨gl,L'⟩,⟨gr,R'⟩,absRecode (carryAdd EQ rfl) rfl (combineAbs E LE RE)⟩

#print axioms retag
#print axioms split
theorem brackets {u v W : Value} (A : AbsAtMost W (add u (neg v))) :
    le u (add v W) ∧ le v (add u W) := by
  have L : Same (add v (add u (neg v))) u := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have R : Same (add u (neg (add u (neg v)))) v := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.neg_add,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact ⟨carryLe L rfl (Spike.Stack.monotone v A.1),carryLe R rfl (Spike.Stack.monotone u A.2)⟩

def CrossModulus (G H : Value → Value → Prop) (z : Value) :=
  ∀ e : Int, 0<e → ∃ k : Int, 0<k ∧ LeftCross G H z k e ∧ RightCross G H z k e

/-- With one seam comparison modulus, choose a single source cutoff for
    every later mesh and every enclosing subinterval in the chart. -/
theorem near {G H : Value → Value → Prop} {a b z : Value} (AZ : le a z) (ZB : le z b)
    (C : CrossModulus G H z) {j : Int} (J : 0<j) :
    ∃ i : Int, 0<i ∧ ∀ k, i≤k → ∀ u v w, InWindow u a b → InWindow v a b →
      le u z → le z v → Block (glue z G H) a b k u v w →
        ∃ l r, Block G a z k u z l ∧ Block H z b k z v r ∧ Near j w (add l r) := by
  obtain ⟨M,MP,Bounds⟩ := CubicTiltFTC.major a b
  let e := j*(M+M)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt J) (Int.add_nonneg (Int.le_of_lt MP) (Int.le_of_lt MP))) (by decide)
  obtain ⟨i,I,L,R⟩ := C e E
  refine ⟨i,I,fun k K u v w WU WV UZ ZV B => ?_⟩
  have K0 := Int.lt_of_lt_of_le I K
  obtain ⟨l,r,LB,RB,A⟩ := split K0 E
    (fun t w O N G => L t w O (FiniteModulusSum.monotone I K N) G)
    (fun t w O N G => R t w O (FiniteModulusSum.monotone I K N) G)
    AZ ZB UZ ZV B
  have W := PacketMeshExact.width_budget J (Bounds u WU) (Bounds v WV)
  obtain ⟨X,Y⟩ := brackets A
  exact ⟨l,r,LB,RB,⟨GaugeLedger.small J E W Y,GaugeLedger.small J E W X⟩⟩

#print axioms near
end CoefficientPole.MixedSeamClamp0320
