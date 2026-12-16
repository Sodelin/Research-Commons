import NonlinearCofinalPush0305
set_option autoImplicit false
namespace CoefficientPole.NonlinearDescendingPush0315
open ModulusZone (Value)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)
open OptionalTailBudget (AbsAtMost)
open GaugeReplay (carryLe carryArea carryAdd)
open AdjacentSplice (Same same_trans)
open NonlinearTaggedPush0305 (pull Exact areaExact)
open MonotoneMeshImage0305 (FineMap)
open FreeSeam (Block)
local notation "M" => RealLinear.mul

def Antitone (P : Value → Value) (a b : Value) : Prop :=
  ∀ x y, InWindow x a b → InWindow y a b → le x y → le (P y) (P x)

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

private theorem reverseArea (x y v : Value) : Same (area x y v) (neg (area y x v)) := by
  simp only [Same,area,AdjacentSplice.delta,neg,Int.mul_sub,Int.sub_mul,
    Int.mul_neg,Int.neg_mul,Int.neg_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem reverseCell (P : Value → Value) {a b y z t : Value} {i j : Int}
    (J : 0<j) (Anti : Antitone P a b) (F : FineMap P a b i j)
    (Y : InWindow y a b) (Z : InWindow z a b) (T : InWindow t a b)
    (YT : Near i y t) (ZT : Near i z t) {G : Value → Value → Prop} {d : Value} (D : G (P t) d) :
    MixedMesh.Spot G (P b) (P a) j (P z) (P y) d := by
  have AB := Spike.Stack.transV Y.1 Y.2
  have A : InWindow a a b := ⟨SignedOrderCore.refl _,AB⟩
  have B : InWindow b a b := ⟨AB,SignedOrderCore.refl _⟩
  exact ⟨P t,Anti t b T B T.2,Anti a t A T T.1,D,
    fun p L R => MonotoneMeshImage0305.spotBetween J (F z t Z T ZT) (F y t Y T YT) L R⟩

/-- Each image cell is reversed, even if it collapses to width zero.
    Its tag may lie off the source cell. No rational inverse of P is
    used, and sums retain total source width as their error budget. -/
theorem pushBlock {P D : Value → Value} {S : Value → Value → Value} {G : Value → Value → Prop}
    {a b u v w : Value} {i j e : Int} (I : 0<i) (J : 0<j) (E : 0<e)
    (Anti : Antitone P a b) (C : Exact P S) (F : FineMap P a b i j)
    (B : ∀ x y t z, InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → G (P t) z → Near e (M z (D t)) (M z (S x y)))
    (U : InWindow u a b) (V : InWindow v a b) (T : Block (pull P D G) a b i u v w) :
    ∃ z, Block G (P b) (P a) j (P v) (P u) z ∧
      AbsAtMost (area u v (unit E)) (add w z) := by
  obtain ⟨g,T⟩ := T
  induction T with
  | @leaf y z w YZ Fine GT =>
    obtain ⟨t,AT,TB,⟨d,Hd,W⟩,Loc⟩ := GT
    have WT : InWindow t a b := ⟨AT,TB⟩
    have YT := Loc y (SignedOrderCore.refl _) YZ
    have ZT := Loc z YZ (SignedOrderCore.refl _)
    have Z : Near i y z := ⟨Fine,fun K => Int.not_le_of_gt (RelationalTail.pos I K) YZ⟩
    have A := cellAbs YZ E (B y z t d U V WT YT ZT Hd)
    have D' := same_trans (areaExact C y z d) (reverseArea ..)
    have N (x : Value) : Same (neg (neg x)) x := by simp only [Same,neg,Int.neg_neg]
    refine ⟨area (P z) (P y) d,⟨StepMesh.Grid.leaf (Anti y z U V YZ) (F y z U V Z).2,
      MixedMesh.Read.leaf (reverseCell P J Anti F U V WT YT ZT Hd)⟩,?_⟩
    exact absRecode (carryAdd (carryArea rfl rfl W.symm) (same_trans (WindowPacket.neg_same D') (N _))) rfl A
  | @join y t z u v g h _ _ IL IR =>
    have WT : InWindow t a b := ⟨Spike.Stack.transV U.1 (StepMesh.ordered g),
      Spike.Stack.transV (StepMesh.ordered h) V.2⟩
    obtain ⟨p,Pp,A⟩ := IL U WT
    obtain ⟨q,Q,B⟩ := IR WT V
    have C : Same (add (add u p) (add v q)) (add (add u v) (add q p)) := by
      simp only [Same,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
        Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega
    exact ⟨add q p,FreeSeam.join Q Pp,absRecode C (GaugeLedger.telescope y t z (unit E)) (OptionalTailBudget.abs_add A B)⟩

private theorem brackets {u v W : Value} (A : AbsAtMost W (add u v)) :
    le u (add (neg v) W) ∧ le (neg v) (add u W) := by
  have L : Same (add (neg v) (add u v)) u := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have R : Same (add u (neg (add u v))) (neg v) := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.neg_add,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact ⟨carryLe L rfl (Spike.Stack.monotone (neg v) A.1),carryLe R rfl (Spike.Stack.monotone u A.2)⟩

theorem push {P D : Value → Value} {S : Value → Value → Value} {G : Value → Value → Prop}
    {a b : Value} (Anti : Antitone P a b) (C : Exact P S)
    (F : ∀ j : Int, 0<j → ∃ i : Int, 0<i ∧ FineMap P a b i j)
    (B : ∀ e : Int, 0<e → ∃ i : Int, 0<i ∧ ∀ x y t z,
      InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → G (P t) z → Near e (M z (D t)) (M z (S x y)))
    {j t : Int} (J : 0<j) (T : 0<t) :
    ∃ i : Int, 0<i ∧ ∀ k, i≤k → ∀ u v w,
      InWindow u a b → InWindow v a b → Block (pull P D G) a b k u v w →
        ∃ z, Block G (P b) (P a) j (P v) (P u) z ∧ Near t w (neg z) := by
  obtain ⟨d,DP,Bounds⟩ := CubicTiltFTC.major a b
  let e := t*(d+d)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt T) (Int.add_nonneg (Int.le_of_lt DP) (Int.le_of_lt DP))) (by decide)
  obtain ⟨i,I,FM⟩ := F j J
  obtain ⟨b',BP,MB⟩ := B e E
  refine ⟨max i b',Int.lt_of_lt_of_le I (Int.le_max_left ..),fun k K u v w U V W => ?_⟩
  have IK := Int.le_trans (Int.le_max_left i b') K
  have BK := Int.le_trans (Int.le_max_right i b') K
  obtain ⟨z,Z,A⟩ := pushBlock (Int.lt_of_lt_of_le I IK) J E Anti C
    (fun x y X Y H => FM x y X Y (FiniteModulusSum.monotone I IK H))
    (fun x y t z X Y Z H L G => MB x y t z X Y Z
      (FiniteModulusSum.monotone BP BK H) (FiniteModulusSum.monotone BP BK L) G) U V W
  have Big := PacketMeshExact.width_budget T (Bounds u U) (Bounds v V)
  obtain ⟨A1,A2⟩ := brackets A
  exact ⟨z,Z,⟨GaugeLedger.small T E Big A2,GaugeLedger.small T E Big A1⟩⟩

#print axioms pushBlock
#print axioms push
end CoefficientPole.NonlinearDescendingPush0315
