import AdaptiveRootGuard2210
import SupportSampleList2215
import SupportMidpointFast2215
set_option autoImplicit false
namespace CoefficientPole.SparsePolynomialController2215
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (le)
open PolynomialDecisionNamed2200 (NamedRoot)
open HybridExact2205 (precheck)
open AdaptiveRootGuard2210 (Meaning)

inductive Result where
  | prefix (r : AdaptiveRootGuard2210.Result)
  | sample (x : Value)
  | subdivision (r : SupportMidpointFast2215.Hit)

def Verdict (p : Row) (a b : Value) : Result → Prop
  | .prefix r => Meaning p a b r
  | .sample _ => NamedRoot p a b
  | .subdivision _ => NamedRoot p a b

def later (p : Row) (a b : Value) (O : le a b)
    (samples : SupportSampleList2215.points a b) (depth : Nat) :
    {r : Result // Verdict p a b r} :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ E =>
    ⟨.prefix (.direct .constantZero),PolynomialDecisionNamed2200.exactZeroBridge p a b a O
       ⟨Int.le_refl _,O⟩ (MasonBasisCoverage.allZeroReads p E a)⟩
  | .nonzero _ _ B _ =>
    match SupportSampleList2215.run B a b O samples with
    | some h => ⟨.sample h.val,h.property.2⟩
    | none =>
      match SupportMidpointFast2215.scanBasis B a b O depth with
      | some h => ⟨.subdivision h.val,h.property⟩
      | none =>
        let z := ExecutableRawDecision.live B a b O
        ⟨.prefix (.fallback z.val),HybridExact2205.certRaw p a b O z.val z.property⟩

def nonconstant (p : Row) (a b : Value) (O : le a b)
    (ds : List Nat) (samples : SupportSampleList2215.points a b) (depth : Nat) :
    {r : Result // Verdict p a b r} :=
  match RawEndpointFast2205.probe p a b O with
  | some h => ⟨.prefix (.direct (.endpoint h.val)),h.property⟩
  | none =>
    match RawQuadraticVertex2210.probe p a b O with
    | some h => ⟨.prefix (.vertex h.val),h.property.1,h.property.2,RawQuadraticVertex2210.root p a b O h⟩
    | none =>
      match H : AdaptivePrunedExact2210.first (precheck p a b O) ds with
      | some n =>
        ⟨.prefix (.prunedAt n),HybridExact2205.certPrefix p a b O n
          (by obtain ⟨_,_,_,_,T⟩ := AdaptivePrunedExact2210.first_hit _ _ _ H; exact T)⟩
      | none => later p a b O samples depth

def run (p : Row) (a b : Value) (O : le a b)
    (ds : List Nat) (samples : SupportSampleList2215.points a b) (depth : Nat) :
    {r : Result // Verdict p a b r} :=
  match ListDegree.lastDegree p.num with
  | none | some 0 =>
    let r := TieredPolynomialDecision2205.run p a b O 0
    ⟨.prefix (.direct r.val),r.property⟩
  | some (_+1) => nonconstant p a b O ds samples depth

def label : Result → Nat
  | .prefix _ => 0
  | .sample _ => 1
  | .subdivision _ => 2

open MovingWindow (atom)
def two : Row := ⟨[1,-8,8],1,by decide⟩
def half : Value := ⟨1,2,by decide⟩
def halfSample : SupportSampleList2215.points (atom 0) (atom 1) :=
  [⟨half,⟨by decide,by decide⟩⟩]
theorem fixtures :
    label (run two (atom 0) (atom 1) (by decide) [0,1] halfSample 0).val=1 ∧
    label (run two (atom 0) (atom 1) (by decide) [0,1] [] 1).val=2 := by decide

#print axioms run
#print axioms fixtures
end CoefficientPole.SparsePolynomialController2215
