import NamedResidualSmall0020
set_option autoImplicit false
namespace CoefficientPole.NamedResidualUniform0020
open ModulusZone (Value)
open RelationalTail (Family Sep)
open MovingWindow (Near atom)
open WindowOscillation (InWindow)
open NamedGraph (constant)
open MetricChart (Close)
open MasonGuardRational (E read)
open MasonGuardBezout (intRow)
open NamedRootUniquenessInterface2225 (RootAt)
open AdjacentSplice (Same)
open FiniteHornerModulus (eval)
open FiniteIntervalBounds (Bounded)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore (positive mulPos)
open SymbolicResidual0015 (disp residual)
open MasonGeneralRationalABC (Row)
local notation "M" => RealLinear.mul
variable {a b : Value} {X : Family}

def Small (F : Value → Value → Value) (a b : Value) (X : Family) :=
  ∀ j : Int, 0<j → ∃ i : Nat, ∀ x y, InWindow x a b → InWindow y a b →
    Close (Int.ofNat i+1) X (constant x) → Near j (F x y) (atom 0)

private theorem self (j : Int) (p : Value) : Near j p p := by
  have H : ¬RelationalTail.Sep j p p := by
    intro A
    unfold RelationalTail.Sep at A
    rw [Int.sub_self, Int.mul_zero] at A
    exact Int.not_le.mpr (Int.mul_pos p.pos p.pos) A
  exact ⟨H,H⟩

private theorem recode {u v w z : Value} {j : Int} (A : Same u v) (B : Same w z)
    (H : Near j v z) : Near j u w :=
  ⟨fun e => H.1 (GaugeReplay.carrySep A B e),fun e => H.2 (GaugeReplay.carrySep B A e)⟩

private theorem term (f : List Int) (R : RootAt (intRow f) a b X) :
    Small (fun x _ => E x f) a b X := by
  intro j J
  obtain ⟨i,I⟩ := R.2.1 j J
  obtain ⟨m,T⟩ := R.2.2 j J
  refine ⟨i+m,fun x y Wx Wy C => ?_⟩
  let u := read (intRow f) x
  have A : RelationalTail.Late (BernsteinLocalMargin2140.namedImage (intRow f) a b X) (i+m) u :=
    ⟨i+m,Nat.le_refl _,x,Wx,C,rfl⟩
  refine recode (show Same (E x f) u from by
    simp [u,MasonGuardRational.read,intRow,Same,RealLinear.mul]) rfl ⟨?_,?_⟩
  · exact T _ _ ⟨m,Nat.le_refl _,rfl⟩ (RelationalTail.lower_cutoff (Nat.le_add_left ..) A)
  · exact I _ _ (RelationalTail.lower_cutoff (Nat.le_add_right ..) A) ⟨i,Nat.le_refl _,rfl⟩

private theorem plus {F G : Value → Value → Value} (A : Small F a b X) (B : Small G a b X) :
    Small (fun x y => add (F x y) (G x y)) a b X := by
  intro j J
  have T := mulPos (positive 1) J
  obtain ⟨i,I⟩ := A _ T
  obtain ⟨m,K⟩ := B _ T
  refine ⟨i+m,fun x y Wx Wy C => ?_⟩
  have P := I x y Wx Wy (NamedContinuity.clip (positive i)
    (Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_add_right ..)) _) C)
  have Q := K x y Wx Wy (NamedContinuity.clip (positive m)
    (Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_add_left ..)) _) C)
  have Z : Same (atom 0) (add (atom 0) (atom 0)) := rfl
  exact recode rfl Z ⟨CircleCompletion.joinNear P.1 Q.1,CircleCompletion.joinNear P.2 Q.2⟩

private theorem times {F H : Value → Value → Value} (A : Small F a b X)
    {N : Int} (P : 0<N) (B : ∀ x y, InWindow x a b → InWindow y a b → Bounded N (H x y)) :
    Small (fun x y => M (H x y) (F x y)) a b X := by
  intro j J
  obtain ⟨i,I⟩ := A ((2*j)*N) (mulPos (mulPos (positive 1) J) P)
  refine ⟨i,fun x y Wx Wy C => ?_⟩
  have z : Bounded 0 (atom 0) := ⟨by decide,by decide⟩
  have T := FiniteProductModulus.bounded_product_near J z (B x y Wx Wy)
      (I x y Wx Wy C) (self ((2*j)*0) (H x y))
  exact recode (by simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc])
      (by simp [Same,RealLinear.mul,atom]) T

private theorem rows (ls : List (List Int)) (A : ∀ f, f ∈ ls → RootAt (intRow f) a b X) :
    Small (fun x y => eval (disp x y) (ls.map (E x))) a b X := by
  induction ls with
  | nil => exact fun j _ => ⟨0,fun _ _ _ _ _ => self j (atom 0)⟩
  | cons f fs ih =>
    obtain ⟨N,P,B⟩ := CubicTiltFTC.major a b
    have K : FiniteQuotientModulus.Control (fun x _ => x) a b :=
      ⟨⟨N,P,fun x _ W _ => B x W⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ H _ => H⟩⟩
    obtain ⟨L,Q,G⟩ := (K.flip.sum K.reflect).bound
    exact plus (times (ih (fun f T => A f (.tail _ T))) Q G) (term f (A f (.head _)))

private theorem takeWitness (ls : List (List Int)) (k : Nat) (p : List Int)
    (H : p ∈ ls.take k) : ∃ j, j<k ∧ ls[j]?.getD [] = p := by
  induction k generalizing ls with
  | zero => exact False.elim (List.not_mem_nil H)
  | succ k ih =>
    cases ls with
    | nil => exact False.elim (List.not_mem_nil H)
    | cons f fs =>
      rcases List.mem_cons.mp H with E|E
      · exact ⟨0,Nat.zero_lt_succ _,E.symm⟩
      · obtain ⟨j,J,F⟩ := ih fs E
        exact ⟨j+1,Nat.succ_lt_succ J,F⟩

theorem fixedYResidualNear (p : Row) (k : Nat)
    (A : ∀ j, j<k → RootAt (intRow (SymbolicShift0000.slot p.num j)) a b X) :
    Small (residual p k) a b X := by
  have H := rows ((SymbolicShift0000.expand p.num).take k) (fun f F => by
    obtain ⟨j,J,E⟩ := takeWitness _ _ _ F
    have Z := A j J
    unfold SymbolicShift0000.slot at Z
    exact E ▸ Z)
  let s := MasonGuardPacket.inverseStock p
  have P := FiniteScalarModulus.major_bounds s
  exact times H P.1 (fun _ _ _ _ => P.2)

#print axioms fixedYResidualNear
end CoefficientPole.NamedResidualUniform0020
