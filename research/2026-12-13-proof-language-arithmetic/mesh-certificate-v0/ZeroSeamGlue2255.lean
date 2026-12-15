import DirectMonotoneCell2245
import NamedRootPanel2235
import BernsteinConstantZero2200
set_option autoImplicit false
namespace CoefficientPole.ZeroSeamGlue2255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedRootUniquenessInterface2225 (RootAt Unique)
open NamedContinuity (Center)
open RelationalTail (Family Lower Upper)
open NamedGraph (Agree constant)
open WindowSlope (le)
open CutAudit (lt)
open PoleFixture (In)

theorem different {x y : Value} (H : lt x y ∨ lt y x) (Z : x.v=0) : y.v≠0 := by
  intro N
  rcases H with A|A <;> (unfold lt at A; simp only [Z,N,Int.zero_mul] at A; omega)

theorem glueUnique (p : Row) {a q b : Value} (AQ : le a q) (QB : le q b)
    (QL : ∀ x, In a q x → lt x q → (read p x).v ≠0)
    (QR : ∀ x, In q b x → lt q x → (read p x).v ≠0)
    (Z : (read p q).v=0) (left : Unique p a q) (right : Unique p q b)
    {X : Family} (R : RootAt p a b X) : Agree X (constant q) := by
  have tr := @BernsteinDyadicCenter2155.trans
  have AB := tr AQ QB
  have LQ : In a q q := ⟨AQ,Int.le_refl _⟩
  have RQ : In q b q := ⟨Int.le_refl _,QB⟩
  have CC := BernsteinLocalMargin2140.rationalCenter (a:=q) (b:=q) (x:=q)
    ⟨Int.le_refl _,Int.le_refl _⟩
  have CL := BernsteinLocalMargin2140.rationalCenter LQ
  have CR := BernsteinLocalMargin2140.rationalCenter RQ
  have ZL : RootAt p a q (constant q) := ⟨CL,BernsteinConstantZero2200.rational_named_zero p a q q LQ Z⟩
  have ZR : RootAt p q b (constant q) := ⟨CR,BernsteinConstantZero2200.rational_named_zero p q b q RQ Z⟩
  have lower (s : Value) (S : lt s q) : Lower X s := by
    by_cases A : s.v*a.d<a.v*s.d
    · exact R.1.2.2.1 s A
    have SI : In a q s := ⟨Int.le_of_not_gt A,Int.le_of_lt S⟩
    have S' : In a b s := ⟨SI.1,tr SI.2 QB⟩
    rcases NamedRootLocation2230.fromNonzero p AB S' (QL s SI S) R.1 R.2 with U|L
    · exfalso
      have CX : Center a q X := ⟨R.1.1,R.1.2.1,R.1.2.2.1,fun t T =>
        CutShape.upper_closed (tr SI.2 (Int.le_of_lt T)) U⟩
      have RX := (NamedRootWindow2230.root_iff p a b a q X
        (fun _ I => ⟨I.1,tr I.2 QB⟩) AB AQ R.1 CX).mp R
      have E := left _ _ RX ZL
      have V := (QuotientNamedCut.same_cuts R.1.1 CL.1 E s).1.mpr (CC.2.2.1 s S)
      exact RelationalTail.disjoint R.1.1 V U
    · exact L
  have upper (s : Value) (S : lt q s) : Upper X s := by
    by_cases B : b.v*s.d<s.v*b.d
    · exact R.1.2.2.2 s B
    have SI : In q b s := ⟨Int.le_of_lt S,Int.le_of_not_gt B⟩
    have S' : In a b s := ⟨tr AQ SI.1,SI.2⟩
    rcases NamedRootLocation2230.fromNonzero p AB S' (QR s SI S) R.1 R.2 with U|L
    · exact U
    · exfalso
      have CX : Center q b X := ⟨R.1.1,R.1.2.1,fun t T => CutShape.lower_closed
        (tr (Int.le_of_lt T) SI.1) L,R.1.2.2.2⟩
      have RX := (NamedRootWindow2230.root_iff p a b q b X
        (fun _ I => ⟨tr AQ I.1,I.2⟩) AB QB R.1 CX).mp R
      have E := right _ _ RX ZR
      have V := (QuotientNamedCut.same_cuts R.1.1 CR.1 E s).2.mpr (CC.2.2.2 s S)
      exact RelationalTail.disjoint R.1.1 L V
  exact ZeroSeamAudit2235.adjacentAgree ⟨R.1.1,R.1.2.1,R.1.2.2.1,upper⟩
    ⟨R.1.1,R.1.2.1,lower,R.1.2.2.2⟩

theorem glueMonotone (p : Row) {a q b : Value} (AQ : le a q) (QB : le q b)
    (Z : (read p q).v=0)
    (L : DirectMonotoneCell2245.Monotone p a q) (R : DirectMonotoneCell2245.Monotone p q b)
    {X : Family} (C : RootAt p a b X) : Agree X (constant q) := by
  have QL (x : Value) (X : In a q x) (T : lt x q) : (read p x).v≠0 := by
    have I : In a q q := ⟨AQ,Int.le_refl _⟩
    rcases L with L|L
    · exact different (.inr (L x q X I T)) Z
    · exact different (.inl (L x q X I T)) Z
  have QR (x : Value) (X : In q b x) (T : lt q x) : (read p x).v≠0 := by
    have I : In q b q := ⟨Int.le_refl _,QB⟩
    rcases R with R|R
    · exact different (.inl (R q x I X T)) Z
    · exact different (.inr (R q x I X T)) Z
  exact glueUnique p AQ QB QL QR Z (DirectMonotoneCell2245.unique p AQ L)
    (DirectMonotoneCell2245.unique p QB R) C

def panel (p : Row) {a q b : Value} (AQ : le a q) (QB : le q b)
    (Z : (read p q).v=0)
    (L : DirectMonotoneCell2245.Monotone p a q) (R : DirectMonotoneCell2245.Monotone p q b) :
    NamedRootPanel2235.Panel p a b :=
  .isolated (BernsteinDyadicCenter2155.trans AQ QB)
    ⟨constant q,⟨BernsteinLocalMargin2140.rationalCenter ⟨AQ,QB⟩,
      BernsteinConstantZero2200.rational_named_zero p a b q ⟨AQ,QB⟩ Z⟩,
      fun _ C => let H := glueMonotone p AQ QB Z L R C; ⟨H.2,H.1⟩⟩

#print axioms glueUnique
#print axioms glueMonotone
#print axioms panel
end CoefficientPole.ZeroSeamGlue2255
