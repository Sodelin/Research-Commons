import BernsteinLocalMarginNamed2145
import BernsteinDyadicCenter2155
set_option autoImplicit false
namespace CoefficientPole.NamedRootIsolation2225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RelationalTail (Family Late Sep)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open BernsteinLocalMargin2140 (namedImage)
open MovingWindow (Near atom)
open MetricChart (Close)
open WindowSlope (le)

def InverseSeparation (p : Row) (a b : Value) : Prop :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ x y, PoleFixture.In a b x → PoleFixture.In a b y →
    Sep k x y → Sep m (read p x) (read p y) ∨ Sep m (read p y) (read p x)

theorem constantClose {k : Int} {x y : Value} (N : Near k x y) :
    Close k (constant x) (constant y) := by
  refine ⟨0,?_⟩
  rintro u v ⟨_,_,E⟩ ⟨_,_,F⟩
  change u=x at E
  change v=y at F
  subst u v
  exact N

private theorem zeroTail {F : Family} (H : Agree F (constant (atom 0))) {k : Int} (K : 0<k) :
    ∃ n, ∀ x, Late F n x → Near k (atom 0) x := by
  obtain ⟨i,I⟩ := NamedContinuity.close_of_agree H K
  exact ⟨i,fun x X => ⟨(I x _ X ⟨i,Nat.le_refl _,rfl⟩).2,(I x _ X ⟨i,Nat.le_refl _,rfl⟩).1⟩⟩

theorem coincide (p : Row) {a b : Value} (AB : le a b) (H : InverseSeparation p a b)
    {X Y : Family} (A : Center a b X) (B : Center a b Y)
    (ZA : Agree (namedImage p a b X) (constant (atom 0)))
    (ZB : Agree (namedImage p a b Y) (constant (atom 0))) :
    Agree X Y := by
  have C (k : Int) (K : 0<k) : Close k X Y := by
    let j := 2*(2*k)
    have K' : 0<2*k := Int.mul_pos (by decide) K
    have J : 0<j := Int.mul_pos (by decide) K'
    obtain ⟨m,M,T⟩ := H j J
    have MM : 0<2*m := Int.mul_pos (by decide) M
    obtain ⟨u,U⟩ := zeroTail ZA MM
    obtain ⟨v,V⟩ := zeroTail ZB MM
    obtain ⟨x,l,r,CX,OX⟩ := NamedContinuity.both AB A J (SignedOrderCore.positive u)
    obtain ⟨y,s,t,CY,OY⟩ := NamedContinuity.both AB B J (SignedOrderCore.positive v)
    have xx := U (read p x) ⟨u,Nat.le_refl _,x,⟨l,r⟩,OX,rfl⟩
    have yy := V (read p y) ⟨v,Nat.le_refl _,y,⟨s,t⟩,OY,rfl⟩
    have e1 : ¬Sep m (read p x) (read p y) := fun E =>
      (RelationalTail.split E (atom 0)).elim xx.2 yy.1
    have e2 : ¬Sep m (read p y) (read p x) := fun E =>
      (RelationalTail.split E (atom 0)).elim yy.2 xx.1
    have N : Near j x y := ⟨fun E => (T x y ⟨l,r⟩ ⟨s,t⟩ E).elim e1 e2,
      fun E => (T y x ⟨s,t⟩ ⟨l,r⟩ E).elim e2 e1⟩
    have SX := (BernsteinLocalMargin2140.rationalCenter (a:=a) (b:=b) (x:=x) ⟨l,r⟩).1
    have SY := (BernsteinLocalMargin2140.rationalCenter (a:=a) (b:=b) (x:=y) ⟨s,t⟩).1
    exact NamedContinuity.join SY (NamedContinuity.join SX CX (constantClose N))
      (NamedContinuity.clip K' (show 2*k≤j by dsimp only [j]; omega) (NamedContinuity.reverse CY))
  constructor
  · intro k K
    obtain ⟨i,I⟩ := C k K
    exact ⟨i,fun _ _ S T => (I _ _ S T).2⟩
  · intro k K
    obtain ⟨i,I⟩ := C k K
    exact ⟨i,fun _ _ S T => (I _ _ T S).1⟩


def gap (x y : Value) : Int := y.v*x.d-x.v*y.d
def stock (x y : Value) : Int := x.d*y.d

private theorem slope_sep {x y u v : Value} {k c d : Int} (K : 0<k) (C : 0<c)
    (S : Sep k x y) (H : c*gap x y*stock u v ≤ d*gap u v*stock x y) :
    Sep (k*d) u v := by
  have SX : 0<stock x y := Int.mul_pos x.pos y.pos
  have SY : 0<stock u v := Int.mul_pos u.pos v.pos
  have G : 0<gap x y := (SignedOrderCore.gap _ _).mp (RelationalTail.pos K S)
  have A : gap x y ≤ c*gap x y := by
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right
      (show (1:Int)≤c from C) (Int.le_of_lt G)
  have B := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left A (Int.le_of_lt K))
    (Int.le_of_lt SY)
  have D := Int.mul_le_mul_of_nonneg_right S (Int.le_of_lt SY)
  have E := Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt K)
  change stock x y ≤ k*gap x y at S
  change stock x y*stock u v ≤ k*gap x y*stock u v at D
  have eq1 : k*(c*gap x y)*stock u v = k*(c*gap x y*stock u v) := by ac_rfl
  have eq2 : k*(d*gap u v*stock x y) = ((k*d)*gap u v)*stock x y := by ac_rfl
  rw [eq1] at B
  rw [eq2] at E
  have T := Int.le_trans D (Int.le_trans B E)
  rw [Int.mul_comm (stock x y) (stock u v)] at T
  exact Int.le_of_mul_le_mul_right T SX

/-- A positive lower secant margin; orientation can vary with the pair. -/
def LowerSlope (p : Row) (a b : Value) (c d : Int) : Prop :=
  ∀ x y, PoleFixture.In a b x → PoleFixture.In a b y → CutAudit.lt x y →
    let u := read p x
    let v := read p y
    c*gap x y*stock u v ≤ d*gap u v*stock x y ∨
    c*gap x y*stock v u ≤ d*gap v u*stock x y

theorem ofSlope (p : Row) {a b : Value} {c d : Int} (C : 0<c) (D : 0<d)
    (H : LowerSlope p a b c d) : InverseSeparation p a b := by
  intro k K
  refine ⟨k*d,Int.mul_pos K D,?_⟩
  intro x y X Y S
  exact (H x y X Y (RelationalTail.pos K S)).elim
    (fun A => .inl (slope_sep K C S A)) (fun A => .inr (slope_sep K C S A))


private theorem pickLow {X : Family} {a b q : Value} (AB : le a b)
    (CX : Center a b X) (h : RelationalTail.Lower X q) (n : Nat) :
    ∃ x, PoleFixture.In a b x ∧ CutAudit.lt q x ∧ Close ((n:Int)+1) X (constant x) := by
  obtain ⟨k,K,i,T⟩ := h
  obtain ⟨x,L,R,C,N⟩ := NamedContinuity.both AB CX K (SignedOrderCore.positive n)
  obtain ⟨j,J⟩ := C
  obtain ⟨z,Z⟩ := CX.1 (i+j)
  have P := T z (RelationalTail.lower_cutoff (Nat.le_add_right _ _) Z)
  have Q := J z x (RelationalTail.lower_cutoff (Nat.le_add_left _ _) Z) ⟨j,Nat.le_refl _,rfl⟩
  refine ⟨x,⟨L,R⟩,?_,N⟩
  apply Int.lt_of_not_ge
  intro E
  exact Q.2 (CutMesh.left K E P)

private theorem pickHigh {X : Family} {a b q : Value} (AB : le a b)
    (CX : Center a b X) (h : RelationalTail.Upper X q) (n : Nat) :
    ∃ x, PoleFixture.In a b x ∧ CutAudit.lt x q ∧ Close ((n:Int)+1) X (constant x) := by
  obtain ⟨k,K,i,T⟩ := h
  obtain ⟨x,L,R,C,N⟩ := NamedContinuity.both AB CX K (SignedOrderCore.positive n)
  obtain ⟨j,J⟩ := C
  obtain ⟨z,Z⟩ := CX.1 (i+j)
  have P := T z (RelationalTail.lower_cutoff (Nat.le_add_right _ _) Z)
  have Q := J z x (RelationalTail.lower_cutoff (Nat.le_add_left _ _) Z) ⟨j,Nat.le_refl _,rfl⟩
  refine ⟨x,⟨L,R⟩,?_,N⟩
  apply Int.lt_of_not_ge
  intro E
  exact Q.1 (CutMesh.right K E P)

def Strict (p : Row) (a b : Value) : Prop :=
  ∀ x y, PoleFixture.In a b x → PoleFixture.In a b y → CutAudit.lt x y →
    CutAudit.lt (read p x) (read p y)

private theorem sepFromLt {x y : Value} (H : CutAudit.lt x y) : Sep (stock x y) x y := by
  have G := (SignedOrderCore.gap _ _).mp H
  change x.d*y.d ≤ (x.d*y.d)*(y.v*x.d-x.v*y.d)
  simpa only [Int.zero_add,Int.mul_one] using Int.mul_le_mul_of_nonneg_left G
    (Int.le_of_lt (Int.mul_pos x.pos y.pos))

theorem strictCoincide (p : Row) {a b : Value} (AB : le a b) (H : Strict p a b)
    {X Y : Family} (A : Center a b X) (B : Center a b Y)
    (ZA : Agree (namedImage p a b X) (constant (atom 0)))
    (ZB : Agree (namedImage p a b Y) (constant (atom 0))) :
    Agree X Y := by
  have C {F G : Family} (U : Center a b F) (V : Center a b G)
      (ZU : Agree (namedImage p a b F) (constant (atom 0)))
      (ZV : Agree (namedImage p a b G) (constant (atom 0)))
      (q : Value) (Q : RelationalTail.Lower F q) : RelationalTail.Lower G q := by
    obtain ⟨s,qs,S⟩ := CutShape.lower_round Q
    rcases (CleanCut.cut V.1 V.2.1).located q s qs with Z|Z
    · exact Z
    · exfalso
      obtain ⟨t,st,T⟩ := CutShape.lower_round S
      obtain ⟨x,I,tx,_⟩ := pickLow AB U T 0
      obtain ⟨y,J,ys,_⟩ := pickHigh AB V Z 0
      have tr := @BernsteinDyadicCenter2155.trans
      have Ust := SignedOrderCore.weak st
      have A_s : PoleFixture.In a b s :=
        ⟨tr J.1 (SignedOrderCore.weak ys),tr Ust (tr (SignedOrderCore.weak tx) I.2)⟩
      have A_t : PoleFixture.In a b t :=
        ⟨tr A_s.1 Ust,tr (SignedOrderCore.weak tx) I.2⟩
      let k := stock (read p s) (read p t)
      have K : 0<k := Int.mul_pos (read p s).pos (read p t).pos
      have W := sepFromLt (H s t A_s A_t st)
      obtain ⟨n,N⟩ := zeroTail ZU (Int.mul_pos (show (0:Int)<2 by decide) K)
      obtain ⟨m,M⟩ := zeroTail ZV (Int.mul_pos (show (0:Int)<2 by decide) K)
      obtain ⟨x',IX,tx',LX⟩ := pickLow AB U T n
      obtain ⟨y',IY,y's,LY⟩ := pickHigh AB V Z m
      have F1 := N _ ⟨n,Nat.le_refl _,x',IX,LX,rfl⟩
      have F2 := M _ ⟨m,Nat.le_refl _,y',IY,LY,rfl⟩
      have W' := CutMesh.right K (SignedOrderCore.weak (H t x' A_t IX tx'))
        (CutMesh.left K (SignedOrderCore.weak (H y' s IY A_s y's)) W)
      exact (RelationalTail.split W' (atom 0)).elim F2.2 F1.1
  exact (RelationalTail.same_iff A.1 B.1 A.2.1 B.2.1).mpr
    (fun q => ⟨C A B ZA ZB q,C B A ZB ZA q⟩)

#print axioms strictCoincide
#print axioms ofSlope
#print axioms coincide
end CoefficientPole.NamedRootIsolation2225
