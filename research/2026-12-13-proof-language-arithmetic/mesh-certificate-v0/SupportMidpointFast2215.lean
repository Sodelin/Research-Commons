import SupportEndpointFast2210
import BernsteinDyadicCenter2155
set_option autoImplicit false
namespace CoefficientPole.SupportMidpointFast2215
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonGuardRational (read)
open MasonSquarefreeSupport (support)
open PolynomialDecisionNamed2200 (NamedRoot)
open RelationalTail (mid)
open WindowSlope (le)

inductive Hit where
  | zero (x : Value)
  | change (x y : Value)

structure Sample (q : Row) where
  x : Value
  n : Int
  exact : n = (read q x).v

def sample (q : Row) (x : Value) : Sample q :=
  ⟨x,(read q x).v,rfl⟩

theorem change {p : Row} (B : Basis p.num) {a b x y : Value} (AB : le a b)
    (L : le a x) (O : le x y) (R : le y b)
    (H : ((read (support B) x).v≤0 ∧ 0≤(read (support B) y).v) ∨
      (0≤(read (support B) x).v ∧ (read (support B) y).v≤0)) : NamedRoot p a b := by
  let f := MasonGridRoot.supportForm (p:=p) B
  have S : RationalProgram.Safe x y f := MasonGridRoot.supportSafe B x y
  have A := RawEndpointFast2205.sides (MasonGridRoot.supportRecode (p:=p) B x)
  have D := RawEndpointFast2205.sides (MasonGridRoot.supportRecode (p:=p) B y)
  have W : MasonGridRoot.BoundedRoot x y (RationalProgram.eval f) := by
    rcases H with H|H
    · exact MasonGridRoot.increasing S O (A.1.mpr H.1) (D.2.mpr H.2)
    · exact MasonGridRoot.decreasing S O (A.2.mpr H.1) (D.1.mpr H.2)
  obtain ⟨F,C,I,Z⟩ := W
  have T := MasonGridRoot.recodeZero (MasonGridRoot.supportRecode (p:=p) B) Z
  have J : ∀ z, RelationalTail.Late F 0 z → PoleFixture.In a b z :=
    fun z zF => ⟨BernsteinDyadicCenter2155.trans L (I z zF).1,
      BernsteinDyadicCenter2155.trans (I z zF).2 R⟩
  exact BernsteinBracketNamed2200.constructive p AB
    ⟨F,C,J,(MasonRepresentedZero.sameCut B ⟨0,J⟩).mp T⟩

def decideCell {p : Row} (B : Basis p.num) {a b : Value} (AB : le a b)
    (x y : Sample (support B)) (L : le a x.x) (O : le x.x y.x) (R : le y.x b) :
    Option { _h : Hit // NamedRoot p a b } :=
  if l : x.n=0 then
    some ⟨.zero x.x,PolynomialDecisionNamed2200.exactZeroBridge p a b x.x AB
      ⟨L,BernsteinDyadicCenter2155.trans O R⟩
      ((MasonSupportZero.exactZero B x.x).mp (x.exact ▸ l))⟩
  else if r : y.n=0 then
    some ⟨.zero y.x,PolynomialDecisionNamed2200.exactZeroBridge p a b y.x AB
      ⟨BernsteinDyadicCenter2155.trans L O,R⟩
      ((MasonSupportZero.exactZero B y.x).mp (y.exact ▸ r))⟩
  else if H : (x.n≤0 ∧ 0≤y.n) ∨ (0≤x.n ∧ y.n≤0) then
    some ⟨.change x.x y.x,change B AB L O R (x.exact ▸ y.exact ▸ H)⟩
  else none

def scan {p : Row} (B : Basis p.num) {a b : Value} (AB : le a b) :
    Nat → (x y : Sample (support B)) → le a x.x → le x.x y.x → le y.x b →
    Option { _h : Hit // NamedRoot p a b }
  | 0, x, y, L, O, R => decideCell B AB x y L O R
  | d+1, x, y, L, O, R =>
    match decideCell B AB x y L O R with
    | some h => some h
    | none =>
      let m := sample (support B) (mid x.x y.x)
      let s := BernsteinDyadicCenter2155.halves O
      match scan B AB d x m L s.1 (BernsteinDyadicCenter2155.trans s.2 R) with
      | some h => some h
      | none => scan B AB d m y (BernsteinDyadicCenter2155.trans L s.1) s.2 R

def scanBasis {p : Row} (B : Basis p.num) (a b : Value) (AB : le a b) (d : Nat) :=
  scan B AB d (sample (support B) a) (sample (support B) b)
    (Int.le_refl _) AB (Int.le_refl _)

def probe (p : Row) (a b : Value) (AB : le a b) (d : Nat) :
    Option { _h : Hit // NamedRoot p a b } :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ E =>
    some ⟨.zero a,PolynomialDecisionNamed2200.exactZeroBridge p a b a AB
      ⟨Int.le_refl _,AB⟩ (MasonBasisCoverage.allZeroReads p E a)⟩
  | .nonzero _ _ B _ => scanBasis B a b AB d

def tag {p : Row} {a b : Value} : Option { _h : Hit // NamedRoot p a b } → Nat
  | none => 0
  | some ⟨.zero _,_⟩ => 1
  | some ⟨.change _ _,_⟩ => 2

open MovingWindow (atom)
def twoEven : Row := ⟨[9,-96,352,-512,256],1,by decide⟩

theorem check : tag (probe twoEven (atom 0) (atom 1) (by decide) 0) = 0 ∧
    tag (probe twoEven (atom 0) (atom 1) (by decide) 1) = 2 := by decide

#print axioms change
#print axioms scan
#print axioms probe
#print axioms check
end CoefficientPole.SupportMidpointFast2215
