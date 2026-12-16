import NamedLeadingBivariate0010
set_option autoImplicit false
namespace CoefficientPole.NamedLeadingTail0015
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedLeadingBivariate0010 (suffix suffixControl leading leadingDiagonal tailGuard)
open NamedBridge0005 (joint diagonal)
open NamedContinuity (Center)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open FiniteQuotientModulus (Control horner)
open FiniteHornerModulus (eval)
open SignedOrderCore PairArithmetic

variable {a b : Value} {X : Family}

/-- Only the tail needs a reciprocal guard; outside values never enter the
    Cauchy witnessed tails. This proves convergence for the bivariate extension. -/
theorem cauchy (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    (G : ∃ i : Nat, ∀ v, Late (joint a b (suffix q k) X) i v → RationalProgram.Away n v)
    (S : Supply X) : Cauchy (joint a b (NamedLeadingBivariate0010.leading p q k) X) := by
  let F : Value → Value → Value := fun _ y => eval y (coefficients p)
  have FC : Control F a b := (horner _).flip
  obtain ⟨M,P,FB⟩ := FC.bound
  have CA := NamedBridge0005.cauchy FC S
  have CB := NamedBridge0005.cauchy (suffixControl (a:=a) (b:=b) q k) S
  obtain ⟨i,G⟩ := G
  intro j J
  have D := mulPos (positive 1) J
  obtain ⟨l,A⟩ := CA ((2*j)*n) (mulPos D N)
  obtain ⟨r,B⟩ := CB (((2*j)*M)*(n*n)) (mulPos (mulPos D P) (mulPos N N))
  let t := i+l+r
  refine ⟨t,?_⟩
  rintro _ _ ⟨h,T,x,y,WX,WY,CX,CY,rfl⟩ ⟨s,U,u,v,WU,WV,CU,CV,rfl⟩
  have one (f : Value → Value → Value) : Late (joint a b f X) t (f x y) :=
    ⟨h,T,x,y,WX,WY,CX,CY,rfl⟩
  have two (f : Value → Value → Value) : Late (joint a b f X) t (f u v) :=
    ⟨s,U,u,v,WU,WV,CU,CV,rfl⟩
  have il : i ≤ t := Nat.le_trans (Nat.le_add_right i l) (Nat.le_add_right (i+l) r)
  have ll : l ≤ t := Nat.le_trans (Nat.le_add_left l i) (Nat.le_add_right (i+l) r)
  have rl : r ≤ t := Nat.le_add_left r (i+l)
  have W₁ := G _ (lower_cutoff il (one (suffix q k)))
  have W₂ := G _ (lower_cutoff il (two (suffix q k)))
  have A₁ := lower_cutoff ll (one F)
  have A₂ := lower_cutoff ll (two F)
  have B₁ := lower_cutoff rl (one (suffix q k))
  have B₂ := lower_cutoff rl (two (suffix q k))
  exact (FiniteProductModulus.bounded_product_near J (FB u v WU WV)
    (RationalProgram.inv_box N W₁) ⟨A _ _ A₂ A₁,A _ _ A₁ A₂⟩
    (RationalProgram.inv_near N W₁ W₂ ⟨B _ _ B₂ B₁,B _ _ B₁ B₂⟩)).2

theorem completion (p q : Row) (k : Nat) {n : Int} (P : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (O : WindowSlope.le a b) (H : Center a b X) {Y : Family}
    (I : ∀ i v, Y i v → joint a b (NamedLeadingBivariate0010.leading p q k) X i v) :
    Supply (joint a b (NamedLeadingBivariate0010.leading p q k) X) ∧
    Cauchy Y ∧ Agree Y (ReducedCompletionAgreement2330.raw p (stockSlot q k) a b X) := by
  have CJ := cauchy p q k (mulPos (positive 1) P) (tailGuard q k P G O H) H.1
  have sub {i : Nat} {v : Value} (h : Late Y i v) : Late (joint a b (NamedLeadingBivariate0010.leading p q k) X) i v := by
    obtain ⟨s,L,V⟩ := h
    exact ⟨s,L,I s v V⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    obtain ⟨x,L,U,Q⟩ := NamedContinuity.approximate O H (positive i)
    exact ⟨_,i,Nat.le_refl _,x,x,⟨L,U⟩,⟨L,U⟩,Q,Q,rfl⟩
  · intro j J
    obtain ⟨i,T⟩ := CJ j J
    exact ⟨i,fun v u V U => T _ _ (sub V) (sub U)⟩
  · intro j J
    obtain ⟨i,T⟩ := CJ j J
    refine ⟨i,?_⟩
    rintro v _ U ⟨s,L,x,W,K,rfl⟩ E
    exact T v _ (sub U) ⟨s,L,x,x,W,W,K,K,rfl⟩ (GaugeReplay.carrySep (leadingDiagonal p q k x).symm rfl E)
  · intro j J
    obtain ⟨i,T⟩ := CJ j J
    refine ⟨i,?_⟩
    rintro _ v ⟨s,L,x,W,K,rfl⟩ U E
    exact T _ v ⟨s,L,x,x,W,W,K,K,rfl⟩ (sub U) (GaugeReplay.carrySep rfl (leadingDiagonal p q k x).symm E)

#print axioms cauchy
#print axioms completion
end CoefficientPole.NamedLeadingTail0015
