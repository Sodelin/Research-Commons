import CompletedRationalCoordinate0330
set_option autoImplicit false
namespace CoefficientPole.CompletedRationalClearing0330
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open AdjacentSplice (Same)
open RationalProgram (inv)
open CompletedRationalCoordinate0330 (Guard reciprocal quotient recipLate reciprocalReady quotientReady quotientAgree)
local notation "prod" => RealLinear.product
local notation "mval" => RealLinear.mul

private theorem pack {F G : Family} {i : Nat} {x y : Value} (X : Late F i x) (Y : Late G i y) :
    Late (prod F G) i (mval x y) := (RealLinear.center F G).pack i x y X Y

private theorem productReady {F G : Family} (RF : Supply F ∧ Cauchy F) (RG : Supply G ∧ Cauchy G) :
    Supply (prod F G) ∧ Cauchy (prod F G) :=
  ⟨RealLinear.supply (RealLinear.center _ _) RF.1 RG.1,
    CompletedHornerArithmetic0055.productCauchy RF.1 RG.1 RF.2 RG.2⟩

private theorem cancelLeft (x y : Value) (H : y.v≠0) :
    Same (mval (mval x (inv y)) y) x := by
  have E := CancelledHoleAudit2325.cancel_mul_inv y x H
  simpa only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using E

private theorem cancelRight (x y : Value) (H : y.v≠0) :
    Same (mval (mval x y) (inv y)) x := by
  have E := CancelledHoleAudit2325.cancel_mul_inv y x H
  simpa only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using E

/-- Read quotient and denominator independently. On a guarded name the
    completed product still agrees with its original numerator. -/
theorem clear {N D : Family} {k : Int} (SN : Supply N ∧ Cauchy N) (SD : Supply D ∧ Cauchy D)
    (K : 0<k) (G : CompletedRationalCoordinate0330.Guard D k) : Agree (prod (quotient N D) D) N := by
  apply CofinalSameAgreement0215.agree (productReady (quotientReady SN SD K G) SD).2 SN.2
  obtain ⟨i,I⟩ := G
  intro n
  obtain ⟨x,X⟩ := SN.1 n
  obtain ⟨y,Y⟩ := SD.1 (max i n)
  have YN := lower_cutoff (Nat.le_max_right i n) Y
  have H := TernarySecantGuard0215.nonzero (I y (lower_cutoff (Nat.le_max_left i n) Y))
  have Z : Late (reciprocal D) n (inv y) := recipLate.mpr ⟨y,YN,rfl⟩
  exact ⟨_,x,pack (pack X Z) YN,X,cancelLeft x y H⟩

theorem unclear {Q D : Family} {k : Int} (SQ : Supply Q ∧ Cauchy Q) (SD : Supply D ∧ Cauchy D)
    (K : 0<k) (G : CompletedRationalCoordinate0330.Guard D k) : Agree (quotient (prod Q D) D) Q := by
  apply CofinalSameAgreement0215.agree (quotientReady (productReady SQ SD) SD K G).2 SQ.2
  obtain ⟨i,I⟩ := G
  intro n
  obtain ⟨x,X⟩ := SQ.1 n
  obtain ⟨y,Y⟩ := SD.1 (max i n)
  have YN := lower_cutoff (Nat.le_max_right i n) Y
  have H := TernarySecantGuard0215.nonzero (I y (lower_cutoff (Nat.le_max_left i n) Y))
  have Z : Late (reciprocal D) n (inv y) := recipLate.mpr ⟨y,YN,rfl⟩
  exact ⟨_,x,pack (pack X YN) Z,X,cancelRight x y H⟩

theorem unique {Q N D : Family} {k : Int}
    (SQ : Supply Q ∧ Cauchy Q) (SN : Supply N ∧ Cauchy N) (SD : Supply D ∧ Cauchy D)
    (K : 0<k) (G : CompletedRationalCoordinate0330.Guard D k) (H : Agree (prod Q D) N) :
    Agree Q (quotient N D) := by
  have A := unclear SQ SD K G
  have P := productReady SQ SD
  have C := quotientReady P SD K G
  exact NamedGraph.trans C.1 ⟨A.2,A.1⟩ (quotientAgree P SD SN SD K K G G H ⟨SD.2,SD.2⟩)

#print axioms clear
#print axioms unclear
#print axioms unique
end CoefficientPole.CompletedRationalClearing0330
