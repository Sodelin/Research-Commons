import SignedRationalLogProduct0405
import ProductPoint0405
set_option autoImplicit false
namespace CoefficientPole.CompletedLogProductTransfer0405
open ModulusZone (Value)
open RelationalTail (Family Supply Late lower_cutoff)
open PiecewiseMesh (pair)
open NamedGraph (Agree)
open MetricChart (Close)
open LogReciprocity0350 (log)
open SignedOrderCore (positive mulPos)

theorem pairClose {F G U V : Family} {j : Int}
    (A : Close (2*j) F U) (B : Close (2*j) G V) : Close j (pair F G) (pair U V) := by
  obtain ⟨n,N⟩ := A
  obtain ⟨m,M⟩ := B
  refine ⟨max n m,?_⟩
  rintro _ _ ⟨i,I,x,y,X,Y,rfl⟩ ⟨h,H,u,v,U0,V0,rfl⟩
  have Ni := Nat.le_trans (Nat.le_max_left n m) I
  have Nh := Nat.le_trans (Nat.le_max_left n m) H
  have Mi := Nat.le_trans (Nat.le_max_right n m) I
  have Mh := Nat.le_trans (Nat.le_max_right n m) H
  have L := N x u (lower_cutoff Ni X) (lower_cutoff Nh U0)
  have R := M y v (lower_cutoff Mi Y) (lower_cutoff Mh V0)
  exact ⟨CircleCompletion.joinNear L.1 R.1,CircleCompletion.joinNear L.2 R.2⟩

/-- A cofinal rational probe scheme for two factors and their actual
    product suffices to transport the signed log product identity.
    No functions selecting the rational probes are used. -/
theorem product {F G H : Family}
    (W : ∀ k : Int, 0<k → ∃ x y : Value, 0<x.v ∧ 0<y.v ∧
      Close k F (log x) ∧ Close k G (log y) ∧
      Close k H (log (RealLinear.mul x y))) : Agree (pair F G) H := by
  have proof (j : Int) (J : 0<j) : Close j (pair F G) H := by
    have J2 := mulPos (positive 1) J
    have J4 := mulPos (positive 1) J2
    have J8 := mulPos (positive 1) J4
    obtain ⟨x,y,X,Y,U,V,T⟩ := W (2*(2*(2*j))) J8
    have P := pairClose U V
    have L := NamedContinuity.close_of_agree (SignedRationalLogProduct0405.product X Y) J4
    have SX := (LogReciprocity0350.ready X).1
    have SY := (LogReciprocity0350.ready Y).1
    have SP := (LogReciprocity0350.ready (x:=RealLinear.mul x y) (Int.mul_pos X Y)).1
    have B := NamedContinuity.join (PiecewiseMesh.supply.mpr ⟨SX,SY⟩) P L
    have C := NamedContinuity.clip J2 (by omega : 2*j≤2*(2*(2*j))) T
    exact NamedContinuity.join SP B (NamedContinuity.reverse C)
  constructor
  · intro j J
    obtain ⟨n,N⟩ := proof j J
    exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · intro j J
    obtain ⟨n,N⟩ := proof j J
    exact ⟨n,fun y x Y X => (N x y X Y).1⟩

#print axioms pairClose
#print axioms product
end CoefficientPole.CompletedLogProductTransfer0405
