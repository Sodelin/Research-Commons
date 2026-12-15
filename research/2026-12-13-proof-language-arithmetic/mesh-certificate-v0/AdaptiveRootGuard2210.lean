import AdaptivePrunedExact2210
import RawQuadraticVertex2210
import SupportEndpointFast2210
import TieredPolynomialDecision2205
set_option autoImplicit false
namespace CoefficientPole.AdaptiveRootGuard2210
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (le)
open PolynomialDecisionNamed2200 (NamedRoot)
open HybridExact2205 (SafeFTC precheck)

inductive Result where
  | direct (r : TieredPolynomialDecision2205.Result)
  | vertex (x : Value)
  | prunedAt (n : Nat)
  | support (r : RawEndpointFast2205.Hit)
  | fallback (r : ExecutableRawDecision.Result)

def Meaning (p : Row) (a b : Value) : Result → Prop
  | .direct r => TieredPolynomialDecision2205.Meaning p a b r
  | .vertex x => PoleFixture.In a b x ∧ (MasonGuardRational.read p x).v=0 ∧ NamedRoot p a b
  | .prunedAt _ => ∃ k, SafeFTC p a b k
  | .support _ => NamedRoot p a b
  | .fallback r => HybridExact2205.Meaning p a b (.raw r)

def later (p : Row) (a b : Value) (O : le a b) :
    {r : Result // Meaning p a b r} :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ E =>
    ⟨.direct .constantZero,PolynomialDecisionNamed2200.exactZeroBridge p a b a O
       ⟨Int.le_refl _,O⟩ (MasonBasisCoverage.allZeroReads p E a)⟩
  | .nonzero _ _ B _ =>
    match SupportEndpointFast2210.probeBasis (p:=p) B a b O with
    | some h => ⟨.support h.val,h.property⟩
    | none =>
      let z := ExecutableRawDecision.live B a b O
      ⟨.fallback z.val,HybridExact2205.certRaw p a b O z.val z.property⟩

def nonconstant (p : Row) (a b : Value) (O : le a b) (ds : List Nat) :
    {r : Result // Meaning p a b r} :=
  match RawEndpointFast2205.probe p a b O with
  | some h => ⟨.direct (.endpoint h.val),h.property⟩
  | none =>
    match RawQuadraticVertex2210.probe p a b O with
    | some h => ⟨.vertex h.val,h.property.1,h.property.2,RawQuadraticVertex2210.root p a b O h⟩
    | none =>
      match H : AdaptivePrunedExact2210.first (precheck p a b O) ds with
      | some n =>
        ⟨.prunedAt n,HybridExact2205.certPrefix p a b O n
          (by obtain ⟨_,_,_,_,T⟩ := AdaptivePrunedExact2210.first_hit _ _ _ H; exact T)⟩
      | none => later p a b O

def run (p : Row) (a b : Value) (O : le a b) (ds : List Nat) :
    {r : Result // Meaning p a b r} :=
  match ListDegree.lastDegree p.num with
  | none | some 0 =>
    let r := TieredPolynomialDecision2205.run p a b O 0
    ⟨.direct r.val,r.property⟩
  | some (_+1) => nonconstant p a b O ds

def label : Result → Nat × Nat
  | .direct _ => (0,0)
  | .vertex _ => (1,0)
  | .prunedAt n => (2,n)
  | .support _ => (3,0)
  | .fallback _ => (4,0)

open MovingWindow (atom)
def pell : Row := ⟨[1,0,-4,0,4],1,by decide⟩
def quartic : Row := ⟨[5,-32,96,-128,64],1,by decide⟩
theorem fixture :
    label (run RawEndpointFast2205.touchRow (atom 0) (atom 1) (by decide) [0,1,2]).val=(1,0) ∧
    label (run quartic (atom 0) (atom 1) (by decide) [0,1,2]).val=(2,1) := by decide
theorem pell_support : label (run pell (atom 0) (atom 1) (by decide) [0,1,2]).val=(3,0) := by decide
#print axioms run
#print axioms fixture
#print axioms pell_support
end CoefficientPole.AdaptiveRootGuard2210
