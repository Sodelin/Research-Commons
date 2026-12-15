import EndpointTaylorScalesExplicit1930
set_option autoImplicit false
namespace MarginScaleTransfer
open ModulusZone (Value)
open RationalProgram (Away)
open MovingWindow (Near atom)
open SignedOrderCore PairArithmetic

theorem fail_mono {k big : Int} {x : Value} (K : 0<k) (H : k≤big)
    (F : ¬Away big x) : ¬Away k x :=
  fun s => F (CanonicalSecantAway.away_monotone K H s)

theorem zero_near {k : Int} {x : Value} : Near k (atom 0) x ↔ ¬Away k x := by
  have P : RelationalTail.Sep k (atom 0) x ↔ x.d ≤ k*x.v := by
    change (1*x.d ≤ k*(x.v*1-0*x.d)) ↔ _
    simp only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero]
  have N : RelationalTail.Sep k x (atom 0) ↔ x.d ≤ k*(-x.v) := by
    change (x.d*1 ≤ k*(0*x.d-x.v*1)) ↔ _
    simp only [Int.mul_one,Int.zero_mul,Int.zero_sub]
  exact ⟨fun H W => W.elim (fun p=>H.1 (P.mpr p)) (fun n=>H.2 (N.mpr n)),
    fun H=>⟨fun p=>H (.inl (P.mp p)),fun n=>H (.inr (N.mp n))⟩⟩

theorem endpoint (x : Value) (H : x.v≠0) : Away x.d x := by
  by_cases P : 0<x.v
  · left
    have G := scale x.pos (show 1≤x.v from P)
    rwa [Int.mul_one] at G
  · right
    have Z : ¬0≤x.v := fun V => H (anti (SignedOrderCore.order P) V)
    have N : x.v<0 := Int.lt_of_not_ge Z
    have G := scale x.pos (show 1≤ -x.v from Int.neg_pos_of_neg N)
    rwa [Int.mul_one] at G

def endpoint_scale (a b : Value) : Int := a.d+b.d

theorem endpoint_pair (a b : Value) (A : a.v≠0) (B : b.v≠0) :
    0 < endpoint_scale a b ∧ Away (endpoint_scale a b) a ∧ Away (endpoint_scale a b) b := by
  have E := FiniteModulusSum.int_sum a.d b.d a.pos b.pos
  exact ⟨tri a.pos E.1,CanonicalSecantAway.away_monotone a.pos E.1 (endpoint a A),
    CanonicalSecantAway.away_monotone b.pos E.2 (endpoint b B)⟩

def scaleN (m k u L C : Int) : Int := EndpointTaylorScales.step (m+k+u) L C

theorem scale_bounds {m k u L C : Int} (M : 0<m) (K : 0<k) (U : 0<u)
    (P : 0<L) (Q : 0≤C) :
    let N := scaleN m k u L C
    0<N ∧ 2*m ≤ N ∧ 8*L*C<N ∧ 2*k≤8*L*N ∧ 2*u≤8*L*N := by
  have A := FiniteModulusSum.int_sum m k M K
  have B := FiniteModulusSum.int_sum (m+k) u (tri M A.1) U
  obtain ⟨Np,Nm,Nc⟩ := EndpointTaylorScalesExplicit.step_bounds (tri M (tri A.1 B.1)) P Q
  change 0<scaleN m k u L C at Np
  change 2*(m+k+u) ≤ scaleN m k u L C at Nm
  change 8*L*C < scaleN m k u L C at Nc
  have Dom : scaleN m k u L C ≤ 8*L*scaleN m k u L C := by
    have v := rightScale Np (show 1≤8*L from mulPos (positive 7) P)
    rwa [Int.one_mul] at v
  exact ⟨Np,Int.le_trans (scale (positive 1) (Int.le_trans A.1 B.1)) Nm,Nc,
    Int.le_trans (scale (positive 1) (Int.le_trans A.2 B.1)) (Int.le_trans Nm Dom),
    Int.le_trans (scale (positive 1) B.2) (Int.le_trans Nm Dom)⟩

theorem small_transfer {k u L N : Int} {x : Value} (K : 0<k) (U : 0<u)
    (A : 2*k ≤ 8*L*N) (B : 2*u ≤ 8*L*N) (H : ¬Away (8*L*N) x) :
    Near (2*k) (atom 0) x ∧ Near (2*u) (atom 0) x :=
  ⟨zero_near.mpr (fail_mono (mulPos (positive 1) K) A H),
   zero_near.mpr (fail_mono (mulPos (positive 1) U) B H)⟩

#print axioms endpoint_pair
#print axioms scale_bounds
#print axioms small_transfer
end MarginScaleTransfer
