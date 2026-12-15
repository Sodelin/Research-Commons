import DirectMonotoneCell2245
import HornerPacket
import FiniteHornerDerivative
import PolynomialAffineDiagonal
set_option autoImplicit false
namespace CoefficientPole.DerivativeGuardMonotone2305
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le area)
open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (atom)
open PoleFixture (In)
open FiniteHornerModulus (eval)
open FiniteHornerDerivative (derivative scale weighted)
open AdjacentSplice (Same)

private theorem areaFloor {G : Value → Value → Prop} {a b x y v l : Value} {k : Int}
    (H : ∀ t w, In a b t → G t w → le l w) (B : FreeSeam.Block G a b k x y v) :
    le (area x y l) v := by
  obtain ⟨g,B⟩ := B
  have trace : IntrinsicCharts.Trace (fun _ w => le l w) x y v := by
    induction B with
    | @leaf _ _ _ XY _ tag =>
      obtain ⟨t,A,C,R,_⟩ := tag
      exact .leaf XY (fun _ _ _ => H t _ ⟨A,C⟩ R)
    | join _ _ P Q => exact .join P Q
  exact IntrinsicCharts.compare (B:=fun _ w => w=l) (fun _ _ _ E F => E.symm ▸ F)
    (.leaf (StepMesh.ordered g) (fun _ _ _ => rfl)) trace

theorem coefficientFloor (cs : List Value) {a b x y l : Value}
    (X : le a x) (Y : le y b) (XY : lt x y)
    (H : ∀ t, In a b t → le l (eval t (derivative cs))) :
    le (area x y l) (PacketMeshExact.increment (PolynomialAffineDiagonal.raw_packet cs a b) x y) := by
  let P := PolynomialAffineDiagonal.raw_packet cs a b
  let inc := PacketMeshExact.increment P x y
  let L := area x y l
  have F (t w : Value) (T : In a b t) (W : WindowPacket.G P t w) : le l w := by
    have S : Same (eval t (derivative cs)) w :=
      AdjacentSplice.same_trans (FiniteHornerDerivative.diagonal t cs).symm W
    exact GaugeReplay.carryLe rfl S (H t T)
  apply Int.le_of_not_gt
  intro V
  let k := inc.d*L.d
  have K : 0<k := Int.mul_pos inc.pos L.pos
  have E : Sep k inc L := by
    have Q := (SignedOrderCore.gap _ _).mp V
    change k≤k*(L.v*inc.d-inc.v*L.d)
    simpa only [Int.zero_add,Int.mul_one] using Int.mul_le_mul_of_nonneg_left Q (Int.le_of_lt K)
  obtain ⟨e,Ee,T⟩ := PacketMeshExact.uniform P k K
  have Dense := PacketBothFTC.dense P
  have D : RationalDensity.Dense (WindowPacket.G P) x y := by
    intro t u v A B L R
    exact ⟨t,P.sec t t,A,B,L,R,rfl⟩
  obtain ⟨w,W⟩ := OrdinaryTag.make XY D e
  have B := OrdinaryTag.embed Ee W X Y
  have G := areaFloor F B
  exact (T e (Int.le_refl _) x y w X Y B).2 (CutMesh.right K G E)

def derivInts (n : Nat) : List Int → List Int
  | [] => []
  | c::cs => (c*Int.ofNat n)::derivInts (n+1) cs

def derivRow (p : Row) : Row := ⟨match p.num with | [] => [] | _::t => derivInts 1 t,p.den,p.live⟩

theorem weightedMap (s : Value) (cs : List Int) (n : Nat) :
    weighted n (cs.map (fun c => RealLinear.mul s (atom c))) =
      (derivInts n cs).map (fun c => RealLinear.mul s (atom c)) := by
  induction cs generalizing n with
  | nil => rfl
  | cons c t ih =>
    simp only [List.map_cons,weighted,derivInts,ih]
    congr 1
    unfold scale RealLinear.mul atom
    simp only [Int.mul_one,Int.mul_assoc]

theorem derivativeRows (p : Row) :
    derivative (MasonGuardPacket.coefficients p) = MasonGuardPacket.coefficients (derivRow p) := by
  unfold MasonGuardPacket.coefficients
  have inv : MasonGuardPacket.inverseStock (derivRow p) = MasonGuardPacket.inverseStock p := by
    cases p
    rfl
  have nums : (derivRow p).num = (match p.num with | [] => [] | _::t => derivInts 1 t) := rfl
  rw [inv,nums]
  cases P : p.num with
  | nil => rfl
  | cons c t =>
    simp only [List.map_cons,derivative,weightedMap]

theorem strictFloor (cs : List Value) {a b x y l : Value}
    (X : le a x) (Y : le y b) (XY : lt x y) (L : 0<l.v)
    (H : ∀ t, In a b t → le l (eval t (derivative cs))) :
    lt (eval x cs) (eval y cs) := by
  have T := coefficientFloor cs X Y XY H
  have V : 0<(area x y l).v := Int.mul_pos ((SignedOrderCore.gap _ _).mp XY) L
  have F := Int.lt_of_lt_of_le (Int.mul_pos V
    (PacketMeshExact.increment (PolynomialAffineDiagonal.raw_packet cs a b) x y).pos) T
  rw [←Int.zero_mul (area x y l).d] at F
  have J := Int.lt_of_mul_lt_mul_right F (Int.le_of_lt (area x y l).pos)
  change 0 < ((eval y cs).v*(eval x cs).d+(-(eval x cs).v)*(eval y cs).d) at J
  rw [Int.neg_mul] at J
  exact Int.lt_of_sub_pos (by simpa only [Int.sub_eq_add_neg] using J)

theorem rowGuard (p : Row) (a b : Value) {k : Int} (K : 0<k)
    (H : ∀ t, In a b t → (read (derivRow p) t).d ≤ k*(read (derivRow p) t).v) :
    DirectMonotoneCell2245.Inc p a b := by
  intro x y X Y O
  let l : Value := ⟨1,k,K⟩
  have F (t : Value) (T : In a b t) :
      le l (eval t (derivative (MasonGuardPacket.coefficients p))) := by
    rw [derivativeRows]
    apply GaugeReplay.carryLe (show Same l l from rfl) (MasonGuardPacket.readPacket (derivRow p) t).symm
    simpa only [le,l,Int.one_mul,Int.mul_comm] using H t T
  exact GaugeReplay.carryLt (MasonGuardPacket.readPacket p x) (MasonGuardPacket.readPacket p y)
    (strictFloor (MasonGuardPacket.coefficients p) X.1 Y.2 O (show (0:Int)<1 by decide) F)


theorem derivReflect (p : Row) :
    derivRow (RowSignReflection.reflected p) = RowSignReflection.reflected (derivRow p) := by
  have inv (cs : List Int) (n : Nat) :
      derivInts n (cs.map Int.neg) = (derivInts n cs).map Int.neg := by
    induction cs generalizing n with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons,derivInts,ih]
      congr 1
      exact Int.neg_mul _ _
  unfold derivRow RowSignReflection.reflected
  cases P : p.num with
  | nil => rfl
  | cons c t => simp only [List.map_cons, inv]

theorem negativeGuard (p : Row) (a b : Value) {k : Int} (K : 0<k)
    (H : ∀ t, In a b t → (read (derivRow p) t).d ≤ k*(-(read (derivRow p) t).v)) :
    DirectMonotoneCell2245.Dec p a b := by
  have h (t : Value) (T : In a b t) :
      (read (derivRow (RowSignReflection.reflected p)) t).d ≤
        k*(read (derivRow (RowSignReflection.reflected p)) t).v := by
    rw [derivReflect,RowSignReflection.read_eq]
    exact H t T
  intro x y X Y O
  have E := rowGuard (RowSignReflection.reflected p) a b K h x y X Y O
  rw [RowSignReflection.read_eq,RowSignReflection.read_eq] at E
  exact Int.lt_of_neg_lt_neg (by simpa only [lt,OrientedCut.neg,Int.neg_mul] using E)

theorem signedGuard (p : Row) (a b : Value) {k : Int} (K : 0<k)
    (H : (∀ t, In a b t → (read (derivRow p) t).d ≤ k*(read (derivRow p) t).v) ∨
         (∀ t, In a b t → (read (derivRow p) t).d ≤ k*(-(read (derivRow p) t).v))) :
    DirectMonotoneCell2245.Monotone p a b :=
  H.elim (fun E => .inl (rowGuard p a b K E)) (fun E => .inr (negativeGuard p a b K E))

#print axioms signedGuard
#print axioms rowGuard
#print axioms derivRow
#print axioms strictFloor
#print axioms coefficientFloor
end CoefficientPole.DerivativeGuardMonotone2305
