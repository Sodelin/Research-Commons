import SlopePath
import RealNegation
set_option autoImplicit false

namespace PairedSlopes
open RationalMesh RealNames MeshNames

abbrev PairCarrier := CompletedCarrier × CompletedCarrier

def timesI (z : PairCarrier) : PairCarrier := (negClass z.2,z.1)
def timesJ (z : PairCarrier) : PairCarrier := (z.2,z.1)
def opposite (z : PairCarrier) : PairCarrier := (negClass z.1,negClass z.2)

theorem timesI_twice (z : PairCarrier) : timesI (timesI z) = opposite z := rfl
theorem timesJ_twice (z : PairCarrier) : timesJ (timesJ z) = z := by
  cases z
  rfl

def pathClass (I : Input) {d c : Nat} (hd : 0<d) (hc : c≤d)
    (path : Nat → SecantGrid d c)
    (shrinks : ∀ k, ∃ n, ∀ i, n≤i → k*(I.rate*TaggedAgreement.span (path i).cells)≤(path i).den) :
    CompletedCarrier :=
  Quotient.mk nameSetoid (slopePath I hd hc path shrinks)

theorem paired_path_transport (F G : Input) {d c : Nat} (hd : 0<d) (hc : c≤d)
    (path : Nat → SecantGrid d c)
    (hF : ∀ k, ∃ n, ∀ i, n≤i → k*(F.rate*TaggedAgreement.span (path i).cells)≤(path i).den)
    (hG : ∀ k, ∃ n, ∀ i, n≤i → k*(G.rate*TaggedAgreement.span (path i).cells)≤(path i).den) :
    let slopes : PairCarrier := (pathClass F hd hc path hF,pathClass G hd hc path hG)
    let samples : PairCarrier :=
      (Quotient.mk nameSetoid (constantName (F.value d c)),
       Quotient.mk nameSetoid (constantName (G.value d c)))
    slopes = samples ∧ timesI slopes = timesI samples ∧ timesJ slopes = timesJ samples := by
  dsimp only
  have x := arbitrary_slope_path_limit F hd hc path hF
  have y := arbitrary_slope_path_limit G hd hc path hG
  have h : (pathClass F hd hc path hF,pathClass G hd hc path hG) =
       (Quotient.mk nameSetoid (constantName (F.value d c)),
        Quotient.mk nameSetoid (constantName (G.value d c))) := by
    unfold pathClass
    rw [x,y]
  exact ⟨h,congrArg timesI h,congrArg timesJ h⟩

-- The algebraic obstruction already occurs in the integer coordinates.
def mulSplit (a b : Int × Int) : Int × Int :=
  (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

theorem split_zero_divisor :
    (1,1) ≠ ((0,0) : Int × Int) ∧ (1,-1) ≠ ((0,0) : Int × Int) ∧
      mulSplit (1,1) (1,-1) = (0,0) := by decide

#print axioms paired_path_transport
#print axioms split_zero_divisor
end PairedSlopes
