import CompletedOffCenterSecant0215
import CofinalSameAgreement0215
set_option autoImplicit false
namespace CoefficientPole.CompletedSecantTelescope0220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open CompletedOffCenterSecant0215 (delta slope value)
open CompletedHornerArithmetic0055 (sum sumCauchy productCauchy)
open DerivativeSeriesChart0155 (Chart)
open PrimitiveIncrement (difference)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open SignedOrderCore (positive mulPos)

private theorem sumAgree {A B C D : Family} (L : Agree A B) (R : Agree C D) :
    Agree (sum A C) (sum B D) := by
  have close (j : Int) (J : 0<j) : MetricChart.Close j (sum A C) (sum B D) := by
    have J2 := mulPos (positive 1) J
    obtain ⟨i,I⟩ := NamedContinuity.close_of_agree L J2
    obtain ⟨s,S⟩ := NamedContinuity.close_of_agree R J2
    refine ⟨max i s,fun _ _ X Y => ?_⟩
    obtain ⟨a,c,AA,CC,rfl⟩ := JointTailTransfer.unpack X
    obtain ⟨b,d,BB,DD,rfl⟩ := JointTailTransfer.unpack Y
    have T := I a b (lower_cutoff (Nat.le_max_left ..) AA) (lower_cutoff (Nat.le_max_left ..) BB)
    have U := S c d (lower_cutoff (Nat.le_max_right ..) CC) (lower_cutoff (Nat.le_max_right ..) DD)
    exact ⟨CircleCompletion.joinNear T.1 U.1,CircleCompletion.joinNear T.2 U.2⟩
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := close j J
  · exact ⟨i,fun _ _ A B => (I _ _ A B).2⟩
  · exact ⟨i,fun _ _ A B => (I _ _ B A).1⟩

private theorem sumReverse (F G : Family) (FC : Cauchy F) (GC : Cauchy G)
    (FS : Supply F) (GS : Supply G) : Agree (sum F (OrientedCut.reverse G)) (difference F G) := by
  apply CofinalSameAgreement0215.agree (sumCauchy FC (OrientedCut.cauchy GC)) (PrimitiveIncrement.below FC GC)
  intro i
  obtain ⟨x,X⟩ := FS i
  obtain ⟨y,Y⟩ := GS i
  have R : Late (OrientedCut.reverse G) i (neg y) := by
    obtain ⟨t,T,Y⟩ := Y
    exact ⟨t,T,y,Y,rfl⟩
  exact ⟨_,_,⟨i,Nat.le_refl _,x,neg y,X,R,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨x,y,X,Y,rfl⟩,rfl⟩

private theorem two (F G H : Family) (FS : Supply F) (GS : Supply G) (HS : Supply H)
    (FC : Cauchy F) (GC : Cauchy G) (HC : Cauchy H) :
    Agree (sum (difference G F) (difference H G)) (difference H F) := by
  apply CofinalSameAgreement0215.agree
    (sumCauchy (PrimitiveIncrement.below GC FC) (PrimitiveIncrement.below HC GC)) (PrimitiveIncrement.below HC FC)
  intro i
  obtain ⟨x,X⟩ := FS i
  obtain ⟨y,Y⟩ := GS i
  obtain ⟨z,Z⟩ := HS i
  have D : Late (difference G F) i (add y (neg x)) := PrimitiveIncrement.late.mpr ⟨y,x,Y,X,rfl⟩
  have E : Late (difference H G) i (add z (neg y)) := PrimitiveIncrement.late.mpr ⟨z,y,Z,Y,rfl⟩
  have T : Same (add (add y (neg x)) (add z (neg y))) (add z (neg x)) := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact ⟨_,_,⟨i,Nat.le_refl _,_,_,D,E,rfl⟩,PrimitiveIncrement.late.mpr ⟨z,x,Z,X,rfl⟩,T⟩

private theorem reflDiff (F : Family) (S : Supply F) (C : Cauchy F) :
    Agree (constant (atom 0)) (difference F F) := by
  let a := atom 0
  have Z := BernsteinLocalMargin2140.rationalCenter (a:=a) (b:=a) (x:=a)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  apply CofinalSameAgreement0215.agree Z.2.1 (PrimitiveIncrement.below C C)
  intro i
  obtain ⟨x,X⟩ := S i
  exact ⟨a,_,⟨i,Nat.le_refl _,rfl⟩,PrimitiveIncrement.late.mpr ⟨x,x,X,X,rfl⟩,
    by simp [a,atom,Same,add,AdjacentSplice.plus,neg,Int.neg_mul,Int.add_right_neg]⟩

def edge (p q : Row) (l k : Nat) (a b : Value) (X Y Z : Family) : Family :=
  RealLinear.product (delta a b Y Z) (slope p q l k a b X Y Z)

def total (E : Family → Family → Family) (Y : Family) : List Family → Family
  | [] => constant (atom 0)
  | Z::zs => sum (E Y Z) (total E Z zs)

def endpoint (Y : Family) : List Family → Family
  | [] => Y
  | Z::zs => endpoint Z zs

private theorem endpointCenter {a b : Value} {Y : Family} (HY : Center a b Y)
    (zs : List Family) (H : ∀ Z∈zs, Center a b Z) : Center a b (endpoint Y zs) := by
  induction zs generalizing Y with
  | nil => exact HY
  | cons Z zs ih =>
    exact ih (H Z List.mem_cons_self) (fun V W => H V (List.mem_cons_of_mem _ W))

/-- Every supplied completed path telescopes the independently read exact
    secant areas. There is no order or apartness requirement on its cells. -/
theorem telescope (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y)
    (zs : List Family) (H : ∀ Z∈zs, Center a b Z) :
    Agree (total (edge p q l k a b X) Y zs)
      (difference (value p q l k a b X (endpoint Y zs)) (value p q l k a b X Y)) := by
  have values (Z : Family) (HZ : Center a b Z) := CompletedOffCenterSecant0215.completeValue p q l k O C HZ
  induction zs generalizing Y with
  | nil =>
    exact reflDiff _ (values Y HY).1 (values Y HY).2
  | cons Z zs ih =>
    have HZ := H Z List.mem_cons_self
    have T := ih HZ (fun V E => H V (List.mem_cons_of_mem _ E))
    have S := CompletedOffCenterSecant0215.exactIncrement p q l k O C HY HZ
    have V := NamedGraph.trans (JointTailTransfer.supply (F:=add) (values Z HZ).1 (OrientedCut.supply (values Y HY).1)) S
      (sumReverse _ _ (values Z HZ).2 (values Y HY).2 (values Z HZ).1 (values Y HY).1)
    have HU := endpointCenter HZ zs (fun T E => H T (List.mem_cons_of_mem _ E))
    have YV := values Y HY
    have ZV := values Z HZ
    have UV := values (endpoint Z zs) HU
    have E := two _ _ _ YV.1 ZV.1 UV.1 YV.2 ZV.2 UV.2
    exact NamedGraph.trans (JointTailTransfer.supply (F:=add) (PrimitiveIncrement.supply ZV.1 YV.1)
      (PrimitiveIncrement.supply UV.1 ZV.1)) (sumAgree V T) E

#print axioms telescope
end CoefficientPole.CompletedSecantTelescope0220
