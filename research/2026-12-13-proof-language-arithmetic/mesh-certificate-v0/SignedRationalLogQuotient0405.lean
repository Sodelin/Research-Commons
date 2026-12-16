import SignedRationalLogProduct0405
set_option autoImplicit false
namespace CoefficientPole.SignedRationalLogQuotient0405
open ModulusZone (Value)
open RelationalTail (Family)
open OrientedCut (reverse)
open RationalProgram (inv)
open LogReciprocity0350 (log)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)

theorem pairNeg (F G : Family) : pair F (reverse G) = difference F G := by
  funext i w
  apply propext
  constructor
  · rintro ⟨x,z,X,Z,rfl⟩
    obtain ⟨y,Y,rfl⟩ := OrientedCut.late.mp Z
    exact ⟨x,y,X,Y,rfl⟩
  · rintro ⟨x,y,X,Y,rfl⟩
    exact ⟨x,_,X,OrientedCut.late.mpr ⟨y,Y,rfl⟩,rfl⟩

theorem quotient {x y : Value} (X : 0<x.v) (Y : 0<y.v) :
    Agree (difference (log x) (log y)) (log (RealLinear.mul x (inv y))) := by
  have P := LogReciprocity0350.ready X
  have IP := ReciprocalOrder0330.invPositive Y
  have Q := LogReciprocity0350.ready IP
  have R := LogReciprocity0350.reciprocal Y
  have E : Agree (pair (log x) (reverse (log y))) (pair (log x) (log (inv y))) :=
    DirectedWindowCalculus.pair_agree ⟨P.2,P.2⟩ ⟨R.2,R.1⟩
  rw [←pairNeg]
  exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨P.1,Q.1⟩) E
    (SignedRationalLogProduct0405.product X IP)

#print axioms quotient
end CoefficientPole.SignedRationalLogQuotient0405
