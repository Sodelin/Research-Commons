import NamedBivariateGuard0030
set_option autoImplicit false
namespace CoefficientPole.NamedBivariateQuotientCongr0035
open ModulusZone (Value)
open RelationalTail (Family Below Late lower_cutoff)
open NamedContinuity (Center)
open NamedGraph (Agree)
open FiniteQuotientModulus (Control)
open RationalProgram (Away inv_box inv_near)
open NamedBivariatePolynomial0030 (evaluate transport)
open NamedBivariateGuard0030 (quotient)
open SignedOrderCore (positive mulPos)
variable {a b : Value} {X X' Y Y' : Family} {F G : Value → Value → Value}

def TailAway (G : Value → Value → Value) (a b : Value) (X Y : Family) (n : Int) :=
  ∃ i : Nat, ∀ d, Late (evaluate a b G X Y) i d → Away n d

private theorem below (CF : Control F a b) (CG : Control G a b)
    (HX : Center a b X) (HX' : Center a b X') (HY : Center a b Y) (HY' : Center a b Y')
    (EX : Agree X X') (EY : Agree Y Y') {n : Int} (N : 0<n)
    (P : TailAway G a b X Y n) (Q : TailAway G a b X' Y' n) :
    Below (evaluate a b (quotient F G) X Y) (evaluate a b (quotient F G) X' Y') := by
  obtain ⟨M,P',FB⟩ := CF.bound
  have CA := NamedBivariatePolynomial0030.congr CF HX.1 HX'.1 HY.1 HY'.1 EX EY
  have CB := NamedBivariatePolynomial0030.congr CG HX.1 HX'.1 HY.1 HY'.1 EX EY
  obtain ⟨i,A⟩ := P
  obtain ⟨i',A'⟩ := Q
  intro j J
  have D := mulPos (positive 1) J
  obtain ⟨l,H⟩ := NamedContinuity.close_of_agree CA (mulPos D N)
  obtain ⟨r,K⟩ := NamedContinuity.close_of_agree CB (mulPos (mulPos D P') (mulPos N N))
  let t := i+i'+l+r
  refine ⟨t,?_⟩
  rintro _ _ ⟨h,T,x,y,WX,WY,CX,CY,rfl⟩ ⟨s,U,u,v,WU,WV,CU,CV,rfl⟩
  have one (f : Value → Value → Value) : Late (evaluate a b f X Y) t (f x y) :=
    ⟨h,T,x,y,WX,WY,CX,CY,rfl⟩
  have two (f : Value → Value → Value) : Late (evaluate a b f X' Y') t (f u v) :=
    ⟨s,U,u,v,WU,WV,CU,CV,rfl⟩
  have il : i≤t := by dsimp [t]; omega
  have jr : i'≤t := by dsimp [t]; omega
  have ll : l≤t := by dsimp [t]; omega
  have rr : r≤t := by dsimp [t]; omega
  have W₁ := A _ (lower_cutoff il (one G))
  have W₂ := A' _ (lower_cutoff jr (two G))
  exact (FiniteProductModulus.bounded_product_near J (FB u v WU WV)
    (inv_box N W₁) (H _ _ (lower_cutoff ll (one F)) (lower_cutoff ll (two F)))
    (inv_near N W₁ W₂ (K _ _ (lower_cutoff rr (one G)) (lower_cutoff rr (two G))))).2

theorem transferGuard (CG : Control G a b) (O : WindowSlope.le a b)
    (HX : Center a b X) (HX' : Center a b X') (HY : Center a b Y) (HY' : Center a b Y')
    (EX : Agree X X') (EY : Agree Y Y') {n : Int} (N : 0<n)
    (P : TailAway G a b X Y n) :
    TailAway G a b X' Y' (2*n) := by
  have NN : 0<2*n := mulPos (positive 1) N
  obtain ⟨l,L⟩ := NamedContinuity.close_of_agree
    (NamedBivariatePolynomial0030.congr CG HX.1 HX'.1 HY.1 HY'.1 EX EY) NN
  obtain ⟨i,I⟩ := P
  obtain ⟨u,U⟩ := NamedBivariatePolynomial0030.supply (F:=G) O HX HY (l+i)
  have A := I u (lower_cutoff (Nat.le_add_left ..) U)
  have AF : RationalProgram.far (2*n) u = true := by
    apply decide_eq_true
    rcases A with A|A
    · exact .inl (by simpa only [Int.mul_assoc] using SignedOrderCore.scale (positive 1) A)
    · exact .inr (by simpa only [Int.mul_assoc] using SignedOrderCore.scale (positive 1) A)
  exact ⟨l,fun v V => RationalProgram.protect AF (L _ _ (lower_cutoff (Nat.le_add_right ..) U) V)⟩

theorem congr (CF : Control F a b) (CG : Control G a b) (O : WindowSlope.le a b)
    (HX : Center a b X) (HX' : Center a b X') (HY : Center a b Y) (HY' : Center a b Y')
    (EX : Agree X X') (EY : Agree Y Y') {n : Int} (N : 0<n)
    (P : TailAway G a b X Y n) :
    Agree (evaluate a b (quotient F G) X Y) (evaluate a b (quotient F G) X' Y') := by
  have NN : 0<2*n := mulPos (positive 1) N
  have T := transferGuard CG O HX HX' HY HY' EX EY N P
  have W : TailAway G a b X Y (2*n) := transferGuard CG O HX HX HY HY
    ⟨HX.2.1,HX.2.1⟩ ⟨HY.2.1,HY.2.1⟩ N P
  exact ⟨below CF CG HX HX' HY HY' EX EY NN W T,
    below CF CG HX' HX HY' HY ⟨EX.2,EX.1⟩ ⟨EY.2,EY.1⟩ NN T W⟩

#print axioms transferGuard
#print axioms congr
end CoefficientPole.NamedBivariateQuotientCongr0035
