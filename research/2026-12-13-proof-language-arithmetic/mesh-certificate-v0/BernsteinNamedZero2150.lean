import BernsteinNamedPruned2145
import BernsteinNamedPell2145
set_option autoImplicit false
namespace CoefficientPole.BernsteinNamedZero2150
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinLocalMargin2140 (NamedAway namedImage namedSupply)
open RelationalTail (Family Supply)
open MovingWindow (atom)
open NamedGraph (constant Agree)

theorem obstructSupply (p : Row) (a b : Value) (X : Family)
    (S : Supply (namedImage p a b X)) (Z : Agree (namedImage p a b X) (constant (atom 0)))
    (C : NamedContinuity.Center a b X) (k : Int) (K : 0<k) :
    ¬ NamedAway p a b k := by
  intro H
  obtain ⟨i,L⟩ := Z.1 k K
  obtain ⟨j,R⟩ := Z.2 k K
  obtain ⟨n,F⟩ := H X C
  obtain ⟨y,Y⟩ := S (i+(j+n))
  have I : i ≤ i+(j+n) := by omega
  have J : j ≤ i+(j+n) := by omega
  have N : n ≤ i+(j+n) := by omega
  have A := L y (atom 0) (RelationalTail.lower_cutoff I Y) ⟨i,Nat.le_refl _,rfl⟩
  have B := R (atom 0) y ⟨j,Nat.le_refl _,rfl⟩ (RelationalTail.lower_cutoff J Y)
  exact (F y (RelationalTail.lower_cutoff N Y)).elim A B

theorem noPrunedGuard (p : Row) (a b : Value) (AB : WindowSlope.le a b)
    (W : 0<BernsteinWindow.gap a b) (X : Family) (C : NamedContinuity.Center a b X)
    (Z : Agree (namedImage p a b X) (constant (atom 0))) (cs : List Value) (n : Nat) :
    (BernsteinPrunedRawFTC2140.run p a b AB n cs).hasGuard=false := by
  cases E : (BernsteinPrunedRawFTC2140.run p a b AB n cs).hasGuard
  · rfl
  · obtain ⟨k,K,H⟩ := (BernsteinNamedPruned2145.exact p a b AB W cs).mp ⟨n,E⟩
    exact False.elim ((obstructSupply p a b X (namedSupply AB C) Z C k K) H)

theorem pellRegression (cs : List Value) (n : Nat) :
    (BernsteinPrunedRawFTC2140.run BernsteinPellRunner2140.pellRow
      (atom 0) (atom 1) (by decide) n cs).hasGuard=false :=
  noPrunedGuard _ _ _ (by decide) (by decide) _
    BernsteinNamedPell2145.centerI BernsteinNamedPell2145.actualRoot cs n

#print axioms obstructSupply
#print axioms noPrunedGuard
#print axioms pellRegression
end CoefficientPole.BernsteinNamedZero2150
