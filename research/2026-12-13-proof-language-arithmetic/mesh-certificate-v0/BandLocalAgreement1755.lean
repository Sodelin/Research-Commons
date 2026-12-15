import RationalLocalReadout1755
set_option autoImplicit false
namespace BandLocalAgreement
open ModulusZone (Value)
open WindowSlope (le)
open RationalDensity (Graph Dense InDomain values)
open CutAudit (lt)
open CutHost (rat)
open MovingWindow (Near)
open RelationalTail (Sep mid)
open UniformTagReplacement (In CrossMod)
open RationalLocalReadout (readings)
open NamedGraph (Agree)
open SquareTagIntegration (ApproxMatch)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
variable {a b x : Value} {A : Graph}

private theorem halves {x y : Value} (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

private theorem gap_sep {x y : Value} (h : lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

private theorem stage_cofinal (n : Nat) {j : Int} (hj : 0<j) :
    ∃ i : Nat,n≤i ∧ j≤stage i := by
  obtain ⟨k,h⟩ := oneRep hj
  change j=stage k at h
  refine ⟨n+k,Nat.le_add_right n k,?_⟩
  rw [h]
  have castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  have q := castLe (Nat.le_add_left k n)
  exact orderJoin q (refl _)

theorem local_matches_band (ab : le a b) (D : Dense A a b) (M : CrossMod A A a b)
    (X : InDomain a b (rat x).L (rat x).U) :
    ApproxMatch (readings A a b x) (values A a b (rat x).L (rat x).U) := by
  intro n j hj
  obtain ⟨i,ni,ji⟩ := stage_cofinal n hj
  obtain ⟨_,l,r,⟨p,q,px,xq,W⟩,fine,rfl⟩ :=
    RationalDensity.every (UniformOrdinateCompletion.thin ab D M) X i
  have jp := mulPos p.pos x.pos
  have jq := mulPos x.pos q.pos
  let k := p.d*x.d+x.d*q.d
  have K := FiniteModulusSum.int_sum (p.d*x.d) (x.d*q.d) jp jq
  obtain ⟨k',_,leK⟩ := stage_cofinal 0 (tri jp K.1)
  refine ⟨k',?_⟩
  intro v V
  obtain ⟨t,I,H,N⟩ := RationalLocalReadout.late V
  have P : lt p t := by
    by_cases E : p.v*t.d<t.v*p.d
    · exact E
    · exact False.elim ((FiniteModulusSum.monotone jp (tri K.1 leK) N).2
        (CutMesh.left jp (order E) (gap_sep px)))
  have Q : lt t q := by
    by_cases E : t.v*q.d<q.v*t.d
    · exact E
    · exact False.elim ((FiniteModulusSum.monotone jq (tri K.2 leK) N).1
        (CutMesh.right jq (order E) (gap_sep xq)))
  obtain ⟨L,R⟩ := W t v I.1 I.2 P Q H
  have μ := halves (Spike.Stack.transV L R)
  have hi := positive i
  have f : Near (stage i) v (mid l r) :=
    ⟨fun e=>fine (CutMesh.left hi L (CutMesh.right hi μ.2 e)),
      fun e=>fine (CutMesh.left hi μ.1 (CutMesh.right hi R e))⟩
  exact ⟨_,⟨i,ni,l,r,⟨p,q,px,xq,W⟩,fine,rfl⟩,FiniteModulusSum.monotone hj ji f⟩

theorem same_rational_readout (ab : le a b) (D : Dense A a b) (M : CrossMod A A a b)
    (X : InDomain a b (rat x).L (rat x).U) :
    Agree (readings A a b x) (values A a b (rat x).L (rat x).U) :=
  SquareTagIntegration.agree_match (RationalDensity.cauchy ab D X) (local_matches_band ab D M X)

#print axioms local_matches_band
#print axioms same_rational_readout
end BandLocalAgreement
