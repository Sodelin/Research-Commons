import CompletedOffCenterSecant0215
import ValueJetMeshComparison0245
set_option autoImplicit false
namespace CoefficientPole.CompletedQuotientLocal0250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy)
open NamedGraph (constant)
open MetricChart (Close)
open MovingWindow (Near)
open NamedContinuity (Center clip join reverse)
open WindowOscillation (InWindow)
open FiniteQuotientModulus (Control)
open RationalProgram (Away inv)
open NamedLeadingBivariate0010 (suffix suffixControl)
open NamedBivariatePolynomial0030 (evaluate)
open DerivativeSeriesChart0155 (Chart)
open ValueJetMeshComparison0245 (actualValue actualGraph)
open CompletedOffCenterSecant0215 (value)
open SignedOrderCore (positive mulPos oneRep)

theorem reciprocal {a b : Value} {F : Value → Value → Value} (C : Control F a b)
    {n : Int} (N : 0<n)
    (G : ∀ x y, InWindow x a b → InWindow y a b → Away n (F x y)) :
    Control (fun x y => inv (F x y)) a b := by
  refine ⟨⟨n,N,fun x y A B => RationalProgram.inv_box N (G x y A B)⟩,?_⟩
  intro j J
  obtain ⟨i,I,T⟩ := C.near (j*(n*n)) (mulPos J (mulPos N N))
  exact ⟨i,I,fun x y u v WX WY WU WV A B =>
    RationalProgram.inv_near N (G x y WX WY) (G u v WU WV)
      (T x y u v WX WY WU WV A B)⟩

theorem control (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) : Control (actualValue p q l k) a b := by
  have H := mulPos (positive 1) (mulPos (positive 1) C.2.1)
  apply (suffixControl p l).product (reciprocal (suffixControl q k) H ?_)
  intro x t WX WT
  exact SquarefreeGuardTransfer.same_away H (HigherQuotientRemainder0050.evalSlots q k x t)
    (DerivativeChartGuards0210.fromChart p q l k C x t WX WT).2

private theorem samplesNear {X Y : Family} {x y : Value} {m : Int}
    (P : 0<m) (SX : Supply X) (SY : Supply Y) (C : Close (2*(2*m)) X Y)
    (L : Close (2*(2*m)) X (constant x)) (R : Close (2*(2*m)) Y (constant y)) :
    Near m x y := by
  have P2 := mulPos (positive 1) P
  obtain ⟨i,I⟩ := join SX (reverse (clip P2 (by omega) L)) (join SY C R)
  exact I x y ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩

theorem continuity {F : Value → Value → Value} {a b : Value} (C : Control F a b)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ X Y X' Y' : Family, Supply X → Supply Y → Supply X' → Supply Y' →
      Close r X X' → Close r Y Y' → Close j (evaluate a b F X Y) (evaluate a b F X' Y') := by
  obtain ⟨m,P,T⟩ := C.near j J
  have R := mulPos (positive 1) (mulPos (positive 1) P)
  obtain ⟨n,N⟩ := oneRep R
  change 2*(2*m)=Int.ofNat n+1 at N
  refine ⟨2*(2*m),R,fun X Y X' Y' SX SY TX TY CX CY => ⟨n,?_⟩⟩
  rintro _ _ ⟨i,I,x,y,WX,WY,AX,AY,rfl⟩ ⟨d,D,u,v,WU,WV,AU,AV,rfl⟩
  have L : 2*(2*m)≤Int.ofNat i+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr I) _
  have U : 2*(2*m)≤Int.ofNat d+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr D) _
  exact T x y u v WX WY WU WV
    (samplesNear P SX TX CX (clip R L AX) (clip R U AU))
    (samplesNear P SY TY CY (clip R L AY) (clip R U AV))

private theorem sample {X : Family} {x y : Value} {m : Int} (M : 0<m) (SX : Supply X)
    (P : Close (2*m) X (constant x)) (Q : Close (2*m) X (constant y)) : Near m x y := by
  obtain ⟨i,I⟩ := join SX (reverse P) Q
  exact I x y ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩

/-- There is one common input radius and one output-read cutoff for all rational
    pairs near the two independently completed inputs, and every late output. -/
theorem anchor (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (HY : Center a b Y) {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∃ n : Nat, ∀ x t w v, InWindow x a b → InWindow t a b →
      Close r X (constant x) → Close r Y (constant t) → actualGraph p q l k x t w →
      Late (value p q l k a b X Y) n v → Near j w v := by
  obtain ⟨m,M,T⟩ := (control p q l k C).near j J
  have R := mulPos (positive 1) M
  obtain ⟨n,N⟩ := oneRep R
  change 2*m=Int.ofNat n+1 at N
  refine ⟨2*m,R,n,?_⟩
  rintro x t w _ WX WT CX CY G ⟨i,I,u,v,WU,WV,AU,AV,rfl⟩
  have L : 2*m≤Int.ofNat i+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr I) _
  have A := T x t u v WX WT WU WV
    (sample M C.1.1 CX (clip R L AU)) (sample M HY.1 CY (clip R L AV))
  exact ⟨fun S => A.1 (GaugeReplay.carrySep G.symm rfl S),
    fun S => A.2 (GaugeReplay.carrySep rfl G.symm S)⟩

#print axioms reciprocal
#print axioms control
#print axioms continuity
#print axioms anchor
end CoefficientPole.CompletedQuotientLocal0250
