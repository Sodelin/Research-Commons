import MasonRawNestedDifference1440
import Init.Data.Int.DivMod.Lemmas
set_option autoImplicit false
namespace CoefficientPole.StockPolynomialContent
open ListDegree (coefficients)
open IntegerRowArithmetic (scale scale_coeff)
open IntegerPseudoEuclid (Live)
open PairArithmetic (timesComm)

def content : List Int → Nat
  | [] => 0
  | x::xs => Nat.gcd x.natAbs (content xs)

def divided (d : Nat) : List Int → List Int
  | [] => []
  | x::xs => (x / Int.ofNat d)::divided d xs

def primitive (p : List Int) : List Int := divided (content p) p

theorem content_dvd (p : List Int) (k : Nat) :
    content p ∣ (coefficients p k).natAbs := by
  induction p generalizing k with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => exact Nat.gcd_dvd_left _ _
    | succ k => exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih k)

private theorem divided_coeff (d : Nat) (p : List Int) (k : Nat) :
    coefficients (divided d p) k=coefficients p k / Int.ofNat d := by
  induction p generalizing k with
  | nil => exact (Int.zero_ediv _).symm
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem exact_scale (p : List Int) (k : Nat) :
    coefficients (scale (Int.ofNat (content p)) (primitive p)) k=coefficients p k := by
  have H : Int.ofNat (content p) ∣ coefficients p k :=
    Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (content_dvd p k))
  rw [scale_coeff,primitive,divided_coeff,timesComm]
  exact Int.ediv_mul_cancel_of_dvd H

theorem content_live {p : List Int} (H : Live p) : content p≠0 := by
  intro e
  obtain ⟨k,N⟩ := H
  have K := exact_scale p k
  rw [scale_coeff,e] at K
  change (0:Int)*_ = _ at K
  rw [PairArithmetic.zeroTimes] at K
  exact N K.symm

theorem scalar_live {p : List Int} (H : Live p) : Int.ofNat (content p)≠0 :=
  fun e=>content_live H (Int.ofNat.inj e)

private theorem content_scale (s : Nat) (p : List Int) :
    content (scale (Int.ofNat s) p)=s*content p := by
  induction p with
  | nil => exact (Nat.mul_zero _).symm
  | cons x xs ih =>
    change Nat.gcd (Int.ofNat s*x).natAbs (content (scale (Int.ofNat s) xs))=_
    rw [Int.natAbs_mul,ih]
    exact Nat.gcd_mul_left _ _ _

private theorem content_congr {p q : List Int} (H : ∀ k,coefficients p k=coefficients q k) :
    content p=content q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons x xs ih =>
      have e : x=0 := (H 0).symm
      change 0=Nat.gcd x.natAbs (content xs)
      rw [e]
      change 0=Nat.gcd 0 (content xs)
      rw [Nat.gcd_zero_left]
      exact ih (fun k=>H (k+1))
  | cons x xs ih =>
    cases q with
    | nil =>
      have e : x=0 := H 0
      change Nat.gcd x.natAbs (content xs)=0
      rw [e]
      change Nat.gcd 0 (content xs)=0
      rw [Nat.gcd_zero_left]
      exact ih (q:=[]) (fun k=>H (k+1))
    | cons y ys =>
      have e : x=y := H 0
      change Nat.gcd x.natAbs (content xs)=Nat.gcd y.natAbs (content ys)
      rw [e,ih (fun k=>H (k+1))]

theorem primitive_one {p : List Int} (H : Live p) : content (primitive p)=1 := by
  have E := (content_scale (content p) (primitive p)).symm.trans (content_congr (exact_scale p))
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (content_live H))
  exact E.trans (Nat.mul_one _).symm

def related {p : List Int} (H : Live p) : MasonStripScale.Rel (primitive p) p :=
  ⟨Int.ofNat (content p),1,scalar_live H,by decide,
    fun k=>(scale_coeff _ _ _).symm.trans ((exact_scale p k).trans (Int.one_mul _).symm)⟩

theorem fixture : content [72,0,-72]=72 ∧ primitive [72,0,-72]=[1,0,-1] := ⟨rfl,rfl⟩

#print axioms content
#print axioms content_dvd
#print axioms exact_scale
#print axioms content_live
#print axioms primitive_one
#print axioms related
#print axioms fixture
end CoefficientPole.StockPolynomialContent
