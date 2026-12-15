import MasonMinimumReportedFactor1800
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace CoefficientPole.MasonCompositeMinimum
open MasonCompactReport (Output compute)
open MasonSparseRejectWitness (produce)
open MasonNegativeInventory (roster entries)
open MasonMinimumReportedFactor (selected)
open MasonCompactRecode (coefficientsAlias)
open MasonActualCanonicalLcm (sameStock)
open MasonCommonFactorAlias (positiveMeet)
open MasonIntegralCanonicalGcd (meetPrimitive)
open MasonContentDivisibilities (product_content)
open MasonCanonicalGcd (actual_greatest)
open MasonGaussSigned (PosLead)
open MasonIntegralBoundary (Integral)
open StockSparseBasis (Entry taggedProduct)
open ListDegree (coefficients last_exact)
open IntegerPseudoEuclid (Live)
open IntegerDegree (Degree)
open StockPolynomialPacking (Divides)
open IntegerRowArithmetic (product product_eval scale_coeff eval_identifies)
open IntegerSynthetic (eval)
open PairArithmetic

private abbrev p : List Int := [0,-1,1]
private abbrev xrow : List Int := [0,1]
private theorem d : Degree (coefficients p) 2 := (last_exact _ _).mp rfl
private theorem live : Live p := ⟨2,d.2⟩
private theorem lin : Degree (coefficients xrow) 1 := (last_exact _ _).mp rfl

private def smaller : Integral xrow p :=
  ⟨[-1,1],fun k=>by cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl⟩

private theorem reject : MasonSparseUnitGuard.test p p=false := by
  cases e : MasonSparseUnitGuard.test p p with
  | false => rfl
  | true =>
    have H := (MasonSparseUnitGuard.exact p p).mp e
    have fail := MasonCoprimeGuardClean.nonconstant_shared d (StockEuclideanTransfer.self p) (StockEuclideanTransfer.self p)
    exact False.elim (fail ((MasonCoprimeGuardClean.exact_guard _ _).mpr H.2.2))

private abbrev F := produce live live reject

private theorem single :
    ∃ O : Output p,compute p=some O ∧ O.entries=[(1,p)] := by
  let K : MasonBasisProperties.Compact p := ⟨2,d,rfl,by decide,rfl⟩
  have T : MasonExternalSparse.Packet p [(1,p)] := by
    refine ⟨.cons K .nil,?_,.cons .nil .nil,1,1,by decide,by decide,?_⟩
    · intro r h
      have e : r=p := List.mem_singleton.mp h
      rw [e]
      rfl
    · intro k
      rw [scale_coeff,scale_coeff,Int.one_mul,Int.one_mul]
      apply eval_identifies
      intro x
      change eval x p=eval x (product (product p [1]) [1])
      rw [product_eval,product_eval]
      change eval x p=eval x p*(1+x*0)*(1+x*0)
      rw [Int.mul_zero,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul]
  have shape : StockSparsePadding.Shape 1 1 [(1,p)] := by
    refine ⟨?_,.cons (fun _ h=>False.elim (List.not_mem_nil h)) .nil⟩
    intro e h
    have E := List.mem_singleton.mp h
    rw [E]
    exact ⟨Nat.le_refl _,by decide,1,rfl⟩
  exact MasonExternalSparse.external_agrees shape T

private def exactShared : MasonSparseRejectWitness.Shared p p :=
  ⟨p,2,by decide,d,StockEuclideanTransfer.self p,StockEuclideanTransfer.self p⟩

private theorem roster_from_alias {a b p0 : List Int} (W : MasonSparseRejectWitness.Shared a b)
    {O : Output p0} (E : compute p0=some O) (K : ∀ k,coefficients W.row k=coefficients p0 k) :
    entries W=O.entries :=
  MasonReportAlgebra.congr_entries (MasonStripScale.flip (coefficientsAlias K)) (roster W).2 E

theorem one_block : entries exactShared=[(1,p)] := by
  obtain ⟨O,H,E⟩ := single
  exact (roster_from_alias exactShared H (fun _=>rfl)).trans E

private theorem selected_singleton {a b : List Int} (W : MasonSparseRejectWitness.Shared a b)
    (f : Entry) (E : entries W=[f]) : (selected W).block=f := by
  have m := (selected W).member
  rw [E] at m
  exact List.mem_singleton.mp m

theorem not_global_minimum :
    (selected exactShared).block=(1,p) ∧ (selected exactShared).index+1=2 ∧
    (Nonempty (Integral xrow p) ∧ Degree (coefficients xrow) 1 ∧ 1<(selected exactShared).index+1) := by
  have E := selected_singleton exactShared (1,p) one_block
  have D := (selected exactShared).degree_exact
  rw [E] at D
  have g := Option.some.inj (((last_exact _ _).mpr D).symm.trans ((last_exact _ _).mpr d))
  exact ⟨E,g,⟨smaller⟩,lin,g.symm ▸ (by decide : 1<2)⟩

#print axioms one_block
#print axioms not_global_minimum
end CoefficientPole.MasonCompositeMinimum
