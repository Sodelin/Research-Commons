import NamedBivariatePolynomial0030
set_option autoImplicit false
namespace CoefficientPole.NamedBivariateRational0030
open ModulusZone (Value)
open MovingWindow (Near)
open NamedGraph (constant Agree)
open RelationalTail (Family Supply)
open NamedBivariatePolynomial0030 (evaluate)
open FiniteQuotientModulus (Control)
open WindowOscillation (InWindow)
open NamedContinuity (Center clip)
open SignedOrderCore PairArithmetic
open MetricChart (Close)
open MasonGeneralRationalABC (Row)
open NamedLeadingBivariate0010 (suffix suffixControl)
variable {a b x y : Value} {F : Value → Value → Value} {X Y : Family}

private theorem readClose {u v : Value} {j : Int}
    (C : Close j (constant u) (constant v)) : Near j u v := by
  obtain ⟨i,I⟩ := C
  exact I _ _ ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩

/-- For two concrete rational points, evaluating independent completed
    samples recovers the exact rational evaluation class. -/
theorem constantPair (C : Control F a b) (Wx : InWindow x a b) (Wy : InWindow y a b) :
    Agree (evaluate a b F (constant x) (constant y)) (constant (F x y)) := by
  have near (j : Int) (J : 0<j) :
      ∃ i : Nat, ∀ z, RelationalTail.Late (evaluate a b F (constant x) (constant y)) i z →
        Near j z (F x y) := by
    obtain ⟨m,P,H⟩ := C.near j J
    obtain ⟨i,I⟩ := oneRep P
    change m=Int.ofNat i+1 at I
    refine ⟨i,?_⟩
    rintro _ ⟨r,R,u,v,Wu,Wv,Cu,Cv,rfl⟩
    have B : m≤Int.ofNat r+1 := by rw [I]; exact Int.add_le_add_right (Int.ofNat_le.mpr R) _
    exact H u v x y Wu Wv Wx Wy
      (readClose (clip P B Cu)).symm (readClose (clip P B Cv)).symm
  constructor
  · intro j J
    obtain ⟨i,H⟩ := near j J
    refine ⟨i,?_⟩
    rintro z _ Z ⟨_,_,rfl⟩
    exact (H _ Z).2
  · intro j J
    obtain ⟨i,H⟩ := near j J
    refine ⟨i,?_⟩
    rintro _ z ⟨_,_,rfl⟩ Z
    exact (H _ Z).1

theorem representatives (C : Control F a b) (SX : Supply X) (SY : Supply Y)
    (Wx : InWindow x a b) (Wy : InWindow y a b) (AX : Agree X (constant x))
    (AY : Agree Y (constant y)) :
    Agree (evaluate a b F X Y) (constant (F x y)) := by
  have PX : Center a b (constant x) := BernsteinLocalMargin2140.rationalCenter Wx
  have PY : Center a b (constant y) := BernsteinLocalMargin2140.rationalCenter Wy
  have O : WindowSlope.le a b := by
    apply Int.le_of_mul_le_mul_right _ x.pos
    have U := Int.mul_le_mul_of_nonneg_right Wx.1 (Int.le_of_lt b.pos)
    have V := Int.mul_le_mul_of_nonneg_right Wx.2 (Int.le_of_lt a.pos)
    change (a.v*x.d)*b.d≤(x.v*a.d)*b.d at U
    change (x.v*b.d)*a.d≤(b.v*x.d)*a.d at V
    change (a.v*b.d)*x.d≤(b.v*a.d)*x.d
    rw [show (a.v*b.d)*x.d=(a.v*x.d)*b.d by ac_rfl,
      show (b.v*a.d)*x.d=(b.v*x.d)*a.d by ac_rfl]
    rw [show (x.v*a.d)*b.d=(x.v*b.d)*a.d by ac_rfl] at U
    exact Int.le_trans U V
  exact NamedGraph.trans (NamedBivariatePolynomial0030.supply O PX PY)
    (NamedBivariatePolynomial0030.congr C SX PX.1 SY PY.1 AX AY)
    (constantPair C Wx Wy)

theorem suffixRepresentatives (p : Row) (k : Nat) (SX : Supply X) (SY : Supply Y)
    (Wx : InWindow x a b) (Wy : InWindow y a b) (AX : Agree X (constant x))
    (AY : Agree Y (constant y)) :
    Agree (evaluate a b (suffix p k) X Y) (constant (suffix p k x y)) :=
  representatives (suffixControl p k) SX SY Wx Wy AX AY

#print axioms constantPair
#print axioms suffixRepresentatives
end CoefficientPole.NamedBivariateRational0030
