import NamedTernaryPolynomial0215
set_option autoImplicit false
namespace CoefficientPole.NamedTernaryContinuity0215
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (constant)
open NamedContinuity (clip reverse join close_of_agree)
open MetricChart (Close)
open MovingWindow (Near)
open SignedOrderCore (positive mulPos oneRep)
open NamedTernaryPolynomial0215 (Control Expr evaluate)

private theorem samplesNear {X Y : Family} {x y : Value} {m : Int}
    (P : 0<m) (SX : Supply X) (SY : Supply Y) (C : Close (2*(2*m)) X Y)
    (L : Close (2*(2*m)) X (constant x)) (R : Close (2*(2*m)) Y (constant y)) :
    Near m x y := by
  have P2 := mulPos (positive 1) P
  have E : 2*m≤2*(2*m) := by omega
  obtain ⟨i,I⟩ := join SX (reverse (clip P2 E L)) (join SY C R)
  exact I x y ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩

theorem continuity {F : Expr} {a b : Value} (C : Control F a b)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ X Y Z X' Y' Z' : Family,
      Supply X → Supply Y → Supply Z → Supply X' → Supply Y' → Supply Z' →
      Close r X X' → Close r Y Y' → Close r Z Z' →
      Close j (evaluate a b F X Y Z) (evaluate a b F X' Y' Z') := by
  obtain ⟨m,P,T⟩ := C.near j J
  have R := mulPos (positive 1) (mulPos (positive 1) P)
  obtain ⟨n,N⟩ := oneRep R
  change 2*(2*m)=Int.ofNat n+1 at N
  refine ⟨2*(2*m),R,fun X Y Z X' Y' Z' SX SY SZ TX TY TZ CX CY CZ => ⟨n,?_⟩⟩
  rintro _ _ ⟨i,I,x,y,z,WX,WY,WZ,AX,AY,AZ,rfl⟩ ⟨d,D,u,v,w,WU,WV,WW,AU,AV,AW,rfl⟩
  have L : 2*(2*m)≤Int.ofNat i+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr I) _
  have U : 2*(2*m)≤Int.ofNat d+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr D) _
  exact T x y z u v w WX WY WZ WU WV WW
    (samplesNear P SX TX CX (clip R L AX) (clip R U AU))
    (samplesNear P SY TY CY (clip R L AY) (clip R U AV))
    (samplesNear P SZ TZ CZ (clip R L AZ) (clip R U AW))

/-- The first two inputs can remain fixed and completed: only the third
    input must approach the diagonal; there is no shared sample sequence. -/
theorem third {F : Expr} {a b : Value} (C : Control F a b)
    {X Y : Family} (SX : Supply X) (SY : Supply Y) (CX : Cauchy X) (CY : Cauchy Y)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ Z, Supply Z → Close r Y Z →
      Close j (evaluate a b F X Y Y) (evaluate a b F X Y Z) := by
  obtain ⟨r,R,T⟩ := continuity C J
  exact ⟨r,R,fun Z SZ D => T X Y Y X Y Z SX SY SY SX SY SZ
    (close_of_agree ⟨CX,CX⟩ R) (close_of_agree ⟨CY,CY⟩ R) D⟩

#print axioms continuity
#print axioms third
end CoefficientPole.NamedTernaryContinuity0215
