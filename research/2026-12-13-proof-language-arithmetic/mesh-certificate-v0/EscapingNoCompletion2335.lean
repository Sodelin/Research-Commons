import ActualQuotientSingularity2330
set_option autoImplicit false
namespace CoefficientPole.EscapingNoCompletion2335
open ModulusZone (Value)
open RelationalTail (Family Supply Late Cauchy Sep lower_cutoff)
open MovingWindow (Near atom)
open NamedGraph (Agree constant)
open SquarefreeGuardTransfer (mag)
open ReducedPoleGrowth2330 (Beyond)

def Escapes (F : Family) : Prop :=
  ∀ M : Int, ∃ n, ∀ v, Late F n v → Beyond M v

def TailBounded (F : Family) : Prop :=
  ∃ M : Int, ∃ n, ∀ v, Late F n v → mag v.v ≤ M*v.d

theorem nearUnitBound {u v : Value} (N : Near 1 u v) :
    mag v.v ≤ (mag u.v+1)*v.d := by
  have L := Int.lt_of_not_ge N.1
  have R := Int.lt_of_not_ge N.2
  change 1*(v.v*u.d-u.v*v.d)<u.d*v.d at L
  change 1*(u.v*v.d-v.v*u.d)<v.d*u.d at R
  rw [Int.one_mul] at L R
  rw [Int.mul_comm v.d u.d] at R
  have A : u.v+u.d≤(mag u.v+1)*u.d := by
    have P : mag u.v*1≤mag u.v*u.d := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤u.d from u.pos)
      (Int.ofNat_zero_le u.v.natAbs)
    have U : u.v≤mag u.v := Int.le_natAbs
    rw [Int.mul_one] at P
    rw [Int.add_mul,Int.one_mul]
    omega
  have B : -u.v+u.d≤(mag u.v+1)*u.d := by
    have P : mag u.v*1≤mag u.v*u.d := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤u.d from u.pos)
      (Int.ofNat_zero_le u.v.natAbs)
    have U : -u.v≤mag u.v := by
      have T : -u.v≤mag (-u.v) := Int.le_natAbs
      unfold mag at T ⊢
      rwa [Int.natAbs_neg] at T
    rw [Int.mul_one] at P
    rw [Int.add_mul,Int.one_mul]
    omega
  have M : (mag u.v+1)*v.d*u.d = ((mag u.v+1)*u.d)*v.d := by ac_rfl
  have P := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt v.pos)
  have Q := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt v.pos)
  rw [Int.add_mul] at P Q
  rw [Int.neg_mul] at Q
  apply Int.le_of_mul_le_mul_right _ u.pos
  rw [M]
  rcases Int.natAbs_eq v.v with E|E
  · change v.v=mag v.v at E
    rw [←E]
    omega
  · change v.v= -mag v.v at E
    rw [E,Int.neg_mul] at R
    omega

theorem cauchyBound {F : Family} (S : Supply F) (C : Cauchy F) : TailBounded F := by
  obtain ⟨n,N⟩ := C 1 (by decide)
  obtain ⟨u,U⟩ := S n
  exact ⟨mag u.v+1,n,fun v V => nearUnitBound ⟨N v u V U,N u v U V⟩⟩

theorem escapesUnbounded {F : Family} (S : Supply F) (E : Escapes F) : ¬TailBounded F := by
  rintro ⟨M,n,N⟩
  obtain ⟨m,M'⟩ := E M
  obtain ⟨v,V⟩ := S (n+m)
  exact (Int.not_lt.mpr (N v (lower_cutoff (Nat.le_add_right _ _) V)))
    (M' v (lower_cutoff (Nat.le_add_left _ _) V))

theorem escapesNotCauchy {F : Family} (S : Supply F) (E : Escapes F) : ¬Cauchy F :=
  fun C => escapesUnbounded S E (cauchyBound S C)

theorem noCompletion {F G : Family} (S : Supply F) (E : Escapes F) (T : Supply G) :
    ¬Agree F G :=
  fun A => escapesNotCauchy S E (NamedGraph.trans T A ⟨A.2,A.1⟩).1

theorem noFiniteValue {F : Family} (S : Supply F) (E : Escapes F) (v : Value) :
    ¬Agree F (constant v) := noCompletion S E (fun i => ⟨v,i,Nat.le_refl _,rfl⟩)

theorem separates {F : Family} (S : Supply F) (E : Escapes F) {k : Int} (K : 0<k) (n : Nat) :
    ∃ u v, Late F n u ∧ Late F n v ∧ (Sep k u v ∨ Sep k v u) := by
  obtain ⟨u,U⟩ := S n
  let M := mag u.v+1
  obtain ⟨i,I⟩ := E M
  obtain ⟨v,V⟩ := S (n+i)
  have H := I v (lower_cutoff (Nat.le_add_left _ _) V)
  refine ⟨u,v,U,lower_cutoff (Nat.le_add_right _ _) V,?_⟩
  by_cases P : u.d*v.d ≤ k*(v.v*u.d-u.v*v.d)
  · exact .inl P
  by_cases Q : v.d*u.d ≤ k*(u.v*v.d-v.v*u.d)
  · exact .inr Q
  exact False.elim ((Int.not_lt.mpr (nearUnitBound (FiniteModulusSum.monotone (by decide) (show 1≤k from K) ⟨P,Q⟩))) H)


theorem atEveryCutoff {F : Family} (S : Supply F) (E : Escapes F) (n : Nat) (M : Int) :
    ∃ v, Late F n v ∧ Beyond M v := by
  obtain ⟨i,I⟩ := E M
  obtain ⟨v,V⟩ := S (n+i)
  exact ⟨v,lower_cutoff (Nat.le_add_right _ _) V,I v (lower_cutoff (Nat.le_add_left _ _) V)⟩

theorem actualNoCompletion {p q : MasonGeneralRationalABC.Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : NamedRootUniquenessInterface2225.RootAt (RationalReduction2325.residualDen R) a b X)
    {G : Family} (S : Supply G) : ¬Agree (ReducedCompletionAgreement2330.punctured p q a b X) G := by
  obtain ⟨T,E⟩ := ActualQuotientSingularity2330.actualPole R Q AB D
  exact noCompletion T E S

theorem actualNotCauchy {p q : MasonGeneralRationalABC.Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : NamedRootUniquenessInterface2225.RootAt (RationalReduction2325.residualDen R) a b X) :
    ¬Cauchy (ReducedCompletionAgreement2330.punctured p q a b X) := by
  obtain ⟨T,E⟩ := ActualQuotientSingularity2330.actualPole R Q AB D
  exact escapesNotCauchy T E

theorem actualNoBound {p q : MasonGeneralRationalABC.Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : NamedRootUniquenessInterface2225.RootAt (RationalReduction2325.residualDen R) a b X) :
    ¬TailBounded (ReducedCompletionAgreement2330.punctured p q a b X) := by
  obtain ⟨T,E⟩ := ActualQuotientSingularity2330.actualPole R Q AB D
  exact escapesUnbounded T E

#print axioms actualNotCauchy
#print axioms actualNoCompletion
#print axioms actualNoBound
#print axioms nearUnitBound
#print axioms cauchyBound
#print axioms escapesNotCauchy
#print axioms noCompletion
#print axioms separates
end CoefficientPole.EscapingNoCompletion2335
