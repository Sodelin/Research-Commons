import RationalCancellationRead2330
set_option autoImplicit false
namespace CoefficientPole.ReducedCompletionAgreement2330
open ModulusZone (Value)
open AdjacentSplice (Same)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open MasonGuardRational (read)
open RelationalTail (Family Late Cauchy)
open NamedGraph (Agree)
open NamedQuotient (name)
open WindowOscillation (InWindow)
open QuotientPacket (val)
open RationalReduction2325 (residualNum residualDen)

def raw (p q : Row) (a b : Value) (X : Family) : Family :=
  name a b (val (coefficients p) (coefficients q)) X

def reduced {p q : Row} (R : RationalReduction2325.Result p q) (a b : Value) (X : Family) : Family :=
  raw (residualNum R) (residualDen R) a b X

theorem aliases {p q : Row} (R : RationalReduction2325.Result p q)
    {a b : Value} {X : Family}
    (H : ∀ x, InWindow x a b → (read q x).v≠0) :
    (∀ i x, Late (raw p q a b X) i x →
      ∃ y, Late (reduced R a b X) i y ∧ Same x y) ∧
    (∀ i y, Late (reduced R a b X) i y →
      ∃ x, Late (raw p q a b X) i x ∧ Same x y) := by
  constructor
  · rintro i _ ⟨j,J,x,I,C,rfl⟩
    exact ⟨_,⟨j,J,x,I,C,rfl⟩,RationalCancellationRead2330.packetAgreement R x (H x I)⟩
  · rintro i _ ⟨j,J,x,I,C,rfl⟩
    exact ⟨_,⟨j,J,x,I,C,rfl⟩,RationalCancellationRead2330.packetAgreement R x (H x I)⟩

theorem namesAgree {p q : Row} (R : RationalReduction2325.Result p q)
    {a b : Value} {X : Family}
    (H : ∀ x, InWindow x a b → (read q x).v≠0)
    (C : Cauchy (reduced R a b X)) :
    Agree (raw p q a b X) (reduced R a b X) := by
  constructor
  · intro k K
    obtain ⟨i,T⟩ := C k K
    refine ⟨i,?_⟩
    intro x y A B E
    obtain ⟨z,Z,S⟩ := (aliases R H).1 i x A
    exact T z y Z B (GaugeReplay.carrySep rfl S E)
  · intro k K
    obtain ⟨i,T⟩ := C k K
    refine ⟨i,?_⟩
    intro x y A B E
    obtain ⟨z,Z,S⟩ := (aliases R H).1 i y B
    exact T x z A Z (GaugeReplay.carrySep S rfl E)

theorem exactCompletion {p q : Row} (R : RationalReduction2325.Result p q)
    {a b : Value} {X : Family} {k : Int}
    (H : ∀ x, InWindow x a b → (read q x).v≠0)
    (K : 0<k) (G : BernsteinLocalMargin2140.NamedAway (residualDen R) a b k)
    (C : NamedContinuity.Center a b X) :
    Agree (raw p q a b X) (reduced R a b X) :=
  namesAgree R H (NamedQuotient.cauchy
    (NamedQuotient.control (coefficients (residualNum R)) (coefficients (residualDen R))
      K (BernsteinNamedFTC2145.transfer K G)) C.1)

/-- Original readings with an explicit domain check. At an original
    zero this is a punctured family, not the totalized inverse at zero. -/
def punctured (p q : Row) (a b : Value) (X : Family) : Family :=
  fun i y => ∃ x, InWindow x a b ∧
    MetricChart.Close (Int.ofNat i+1) X (NamedGraph.constant x) ∧
    (read q x).v≠0 ∧ y=val (coefficients p) (coefficients q) x

theorem puncturedLifts {p q : Row} (R : RationalReduction2325.Result p q)
    {a b : Value} {X : Family} {i : Nat} {x : Value}
    (L : Late (punctured p q a b X) i x) :
    ∃ z, Late (reduced R a b X) i z ∧ Same x z := by
  obtain ⟨j,J,t,I,C,N,rfl⟩ := L
  exact ⟨_,⟨j,J,t,I,C,rfl⟩,RationalCancellationRead2330.packetAgreement R t N⟩

/-- When actual original-domain samples are cofinal, they recover the
    same completed value as the guard-certified reduced quotient. -/
theorem puncturedExtension {p q : Row} (R : RationalReduction2325.Result p q)
    {a b : Value} {X : Family} {k : Int}
    (S : RelationalTail.Supply (punctured p q a b X))
    (K : 0<k) (G : BernsteinLocalMargin2140.NamedAway (residualDen R) a b k)
    (C : NamedContinuity.Center a b X) :
    RelationalTail.Supply (punctured p q a b X) ∧
      Agree (punctured p q a b X) (reduced R a b X) := by
  have CF := NamedQuotient.cauchy
    (NamedQuotient.control (coefficients (residualNum R)) (coefficients (residualDen R))
      K (BernsteinNamedFTC2145.transfer K G)) C.1
  refine ⟨S,?_⟩
  constructor
  · intro j J
    obtain ⟨i,T⟩ := CF j J
    refine ⟨i,?_⟩
    intro x y A B E
    obtain ⟨z,Z,H⟩ := puncturedLifts R A
    exact T z y Z B (GaugeReplay.carrySep rfl H E)
  · intro j J
    obtain ⟨i,T⟩ := CF j J
    refine ⟨i,?_⟩
    intro x y A B E
    obtain ⟨z,Z,H⟩ := puncturedLifts R B
    exact T x z A Z (GaugeReplay.carrySep H rfl E)

#print axioms puncturedExtension
#print axioms aliases
#print axioms exactCompletion
end CoefficientPole.ReducedCompletionAgreement2330
