import CommonStockBracket2215
import BernsteinBracketNamed2200
import FixedRecode
set_option autoImplicit false
namespace CoefficientPole.SupportTrackedRoot2220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read)
open CommonStockBracket2215 (Cell low high track walk bounds ofEndpoints)
open AdjacentSplice (Same)
open RelationalTail (Family Late Sep)
open MovingWindow (Near atom)
open NamedGraph (Agree constant)
open WindowSlope (le)
open OrientedCut (neg)
open BracketRootInterface (Packet Name)

def orient (r : Bool) (v : Value) : Value := if r then neg v else v

theorem orientSame (r : Bool) {x y : Value} (H : Same x y) : Same (orient r x) (orient r y) := by
  cases r
  · exact H
  · change (-x.v)*y.d=(-y.v)*x.d
    rw [Int.neg_mul,Int.neg_mul,show x.v*y.d=y.v*x.d from H]

theorem orientNear (r : Bool) {x y : Value} {k : Int} (H : Near k x y) :
    Near k (orient r x) (orient r y) := by
  cases r
  · exact H
  · exact ⟨fun A=>H.2 (OrientedCut.reflected.mp A),fun A=>H.1 (OrientedCut.reflected.mp A)⟩

theorem dropOrient (r : Bool) {F : Family} {f : Value → Value}
    (H : MasonRepresentedZero.IsZero (fun x => orient r (f x)) F) :
    MasonRepresentedZero.IsZero f F := by
  cases r
  · exact H
  · constructor
    · intro k K
      obtain ⟨n,N⟩ := H.2 k K
      refine ⟨n,?_⟩
      rintro _ _ ⟨j,J,x,X,rfl⟩ ⟨i,I,rfl⟩ bad
      exact N _ _ ⟨i,I,rfl⟩ ⟨j,J,x,X,rfl⟩ (OrientedCut.reflected.mpr bad)
    · intro k K
      obtain ⟨n,N⟩ := H.1 k K
      refine ⟨n,?_⟩
      rintro _ _ ⟨i,I,rfl⟩ ⟨j,J,x,X,rfl⟩ bad
      exact N _ _ ⟨j,J,x,X,rfl⟩ ⟨i,I,rfl⟩ (OrientedCut.reflected.mpr bad)

def side (f : Value → Int) (c : Cell) := decide (f (CommonStockBracket2215.middle c)<0)
def step (f : Value → Int) (c : Cell) :=
  if side f c then CommonStockBracket2215.right c else CommonStockBracket2215.left c

def stage (f : Value → Int) (c : Cell) : Nat → Cell
  | 0 => c
  | n+1 => step f (stage f c n)

theorem stage_step (f : Value → Int) (c : Cell) (n : Nat) :
    stage f (step f c) n = step f (stage f c n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stage,ih]

theorem sameStage (f : Value → Int) (c : Cell) (n : Nat) :
    stage f c n = walk c (track f c n) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change step f (stage f c n) = walk (step f c) (track f (step f c) n)
    rw [←stage_step,ih]

theorem nested (f : Value → Int) (c : Cell) {i j : Nat} (H : i≤j) :
    le (low (stage f c i)) (low (stage f c j)) ∧
    le (high (stage f c j)) (high (stage f c i)) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero H]; exact ⟨Int.le_refl _,Int.le_refl _⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le H with E|E
    · rw [E]; exact ⟨Int.le_refl _,Int.le_refl _⟩
    obtain ⟨L,R⟩ := ih (Nat.le_of_lt_succ E)
    have T := CommonStockBracket2215.childInside (stage f c j) (side f (stage f c j))
    exact ⟨BernsteinDyadicCenter2155.trans L T.1,BernsteinDyadicCenter2155.trans T.2 R⟩

def packet (f : Value → Value) (c : Cell)
    (F : ∀ x y, Same x y → Same (f x) (f y))
    (H : CommonStockBracket2215.Flanks (fun x => (f x).v) c) : Packet f where
  lo n := low (stage (fun x => (f x).v) c n)
  hi n := high (stage (fun x => (f x).v) c n)
  ordered n := bounds _
  nested _ _ H := nested _ _ H
  narrows k _ := ⟨CommonStockBracket2215.depthFor k c,by
    rw [sameStage]
    exact CommonStockBracket2215.calibrated k c (fun x => (f x).v)⟩
  flank n := by
    rw [sameStage]
    exact CommonStockBracket2215.track_flanks _ (fun x y E => RawEndpointFast2205.sides (F x y E)) c H n

theorem centered {f : Value → Value} (P : Packet f) {a b : Value} (AB : le a b)
    (W : ∀ x, Late (Name P) 0 x → PoleFixture.In a b x) : NamedContinuity.Center a b (Name P) := by
  refine ⟨BracketRootInterface.supplied P,BracketRootInterface.cauchy P,?_,?_⟩
  · intro q E
    obtain ⟨k,K,n,T⟩ := (BernsteinLocalMargin2140.rationalCenter (a:=a) (b:=b) (x:=a)
      ⟨Int.le_refl _,AB⟩).2.2.1 q E
    exact ⟨k,K,0,fun x H => CutMesh.right K (W x H).1 (T a ⟨n,Nat.le_refl _,rfl⟩)⟩
  · intro q E
    obtain ⟨k,K,n,T⟩ := (BernsteinLocalMargin2140.rationalCenter (a:=a) (b:=b) (x:=b)
      ⟨AB,Int.le_refl _⟩).2.2.2 q E
    exact ⟨k,K,0,fun x H => CutMesh.left K (W x H).2 (T b ⟨n,Nat.le_refl _,rfl⟩)⟩

def orientedSupport {p : Row} (B : Basis p.num) (r : Bool) (x : Value) : Value :=
  orient r (RationalProgram.eval (MasonGridRoot.supportForm (p:=p) B) x)

theorem named {p : Row} (B : Basis p.num) (r : Bool) (a b : Value) (AB : le a b)
    (H : CommonStockBracket2215.Flanks (fun x => (orientedSupport (p:=p) B r x).v) (ofEndpoints a b AB)) :
    let c := ofEndpoints a b AB
    let f := orientedSupport (p:=p) B r
    ∃ X : Family, NamedContinuity.Center a b X ∧
      Agree (BernsteinLocalMargin2140.namedImage p a b X) (constant (atom 0)) ∧
      ∀ n x, Late X n x →
        PoleFixture.In (low (walk c (track (fun t => (f t).v) c n)))
          (high (walk c (track (fun t => (f t).v) c n))) x := by
  dsimp only
  let c := ofEndpoints a b AB
  let f := orientedSupport (p:=p) B r
  have F (x y : Value) (Q : Same x y) : Same (f x) (f y) :=
    orientSame r (RationalProgram.Fixed.eval_same _ Q)
  let P := packet f c F H
  have E := CommonStockBracket2215.rootEndpoints a b AB
  have W (x : Value) (J : Name P 0 x) : PoleFixture.In a b x :=
    ⟨GaugeReplay.carryLe E.1 rfl J.1,GaugeReplay.carryLe rfl E.2 J.2⟩
  have BW (x : Value) (J : Late (Name P) 0 x) : PoleFixture.In a b x :=
    W x (BracketRootInterface.late_bounds J)
  have C := centered P AB BW
  have Z := (LocalBracketRoot.root_on P (by
    intro k K
    obtain ⟨M,T⟩ := RationalProgram.modulus (MasonGridRoot.supportSafe (p:=p) B a b) K
    exact ⟨_,M,fun x y X Y N => orientNear r (T x y (W x X) (W y Y) N)⟩)).2
  have Z' := MasonGridRoot.recodeZero (MasonGridRoot.supportRecode (p:=p) B)
    (dropOrient r (show MasonRepresentedZero.IsZero (fun x => orient r
      (RationalProgram.eval (MasonGridRoot.supportForm (p:=p) B) x)) (Name P) from Z))
  have Orig := (MasonRepresentedZero.sameCut B ⟨0,BW⟩).mp Z'
  refine ⟨Name P,C,BernsteinBracketNamed2200.agree_image p C BW Orig,?_⟩
  intro n x I
  have J := BracketRootInterface.late_bounds I
  change PoleFixture.In (low (stage (fun t => (f t).v) c n)) (high (stage (fun t => (f t).v) c n)) x at J
  rwa [sameStage] at J

theorem fromBracket {p : Row} (B : Basis p.num) (a b : Value) (AB : le a b)
    (H : ((read (support B) a).v≤0 ∧ 0≤(read (support B) b).v) ∨
      (0≤(read (support B) a).v ∧ (read (support B) b).v≤0)) :
    let c := ofEndpoints a b AB
    ∃ r : Bool, ∃ X : Family, NamedContinuity.Center a b X ∧
      Agree (BernsteinLocalMargin2140.namedImage p a b X) (constant (atom 0)) ∧
      ∀ n x, Late X n x →
        PoleFixture.In
          (low (walk c (track (fun t => (orientedSupport (p:=p) B r t).v) c n)))
          (high (walk c (track (fun t => (orientedSupport (p:=p) B r t).v) c n))) x := by
  dsimp only
  let c := ofEndpoints a b AB
  have E := CommonStockBracket2215.rootEndpoints a b AB
  have L := RawEndpointFast2205.sides (AdjacentSplice.same_trans
    (MasonGridRoot.supportRecode (p:=p) B (low c)) (MasonRootFiber.readInput (support B) E.1))
  have R := RawEndpointFast2205.sides (AdjacentSplice.same_trans
    (MasonGridRoot.supportRecode (p:=p) B (high c)) (MasonRootFiber.readInput (support B) E.2))
  rcases H with H|H
  · exact ⟨false,named B false a b AB ⟨L.1.mpr H.1,R.2.mpr H.2⟩⟩
  · exact ⟨true,named B true a b AB
      ⟨by have V := L.2.mpr H.1; change -(RationalProgram.eval (MasonGridRoot.supportForm (p:=p) B) (low c)).v ≤ 0; omega,
       by have V := R.1.mpr H.2; change 0 ≤ -(RationalProgram.eval (MasonGridRoot.supportForm (p:=p) B) (high c)).v; omega⟩⟩

#print axioms fromBracket
#print axioms sameStage
#print axioms named
end CoefficientPole.SupportTrackedRoot2220
