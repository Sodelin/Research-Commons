import MasonFiniteDistributivity1715
set_option autoImplicit false
namespace CoefficientPole.MasonFiniteRectangle
open MasonFiniteLattice (Row EqCoeff gcd_exact lcm_exact gcd_normalized lcm_normalized)
open MasonFiniteDistributivity (gcdf lcmf gcd_recode)
open MasonLiveDistributivity (gcd lcm)
open MasonIntegralGcdTotal (trans alias)
open MasonIntegralBoundary (Integral)
open MasonTotalLcmAlgebra (equivalent)

theorem gcd_append (xs ys : List Row) : EqCoeff (gcdf (xs++ys)) (gcd (gcdf xs) (gcdf ys)) := by
  let a := gcdf (xs++ys)
  let b := MasonIntegralGcdTotal.compute (gcdf xs) (gcdf ys)
  have H : ∀ z,z∈xs++ys → Nonempty (Integral a z) := (gcd_exact _ _).mp ⟨alias (fun _=>rfl)⟩
  obtain ⟨L⟩ := (gcd_exact xs a).mpr (fun z zIn=>H z (List.mem_append.mpr (.inl zIn)))
  obtain ⟨R⟩ := (gcd_exact ys a).mpr (fun z zIn=>H z (List.mem_append.mpr (.inr zIn)))
  have toA : Nonempty (Integral b.row a) := by
    apply (gcd_exact _ _).mpr
    intro z zIn
    cases List.mem_append.mp zIn with
    | inl I =>
      obtain ⟨U⟩ := (gcd_exact xs _).mp ⟨alias (fun _=>rfl)⟩ z I
      exact ⟨trans b.left U⟩
    | inr I =>
      obtain ⟨U⟩ := (gcd_exact ys _).mp ⟨alias (fun _=>rfl)⟩ z I
      exact ⟨trans b.right U⟩
  obtain ⟨T⟩ := toA
  exact equivalent (gcd_normalized (xs++ys)) (MasonTotalGcdAlgebra.normalized _ _)
    (b.greatest L R) T

theorem lcm_append (xs ys : List Row) : EqCoeff (lcmf (xs++ys)) (lcm (lcmf xs) (lcmf ys)) := by
  let a := lcmf (xs++ys)
  let b := MasonIntegralLcmTotal.compute (lcmf xs) (lcmf ys)
  have H : ∀ z,z∈xs++ys → Nonempty (Integral z a) := (lcm_exact _ _).mp ⟨alias (fun _=>rfl)⟩
  obtain ⟨L⟩ := (lcm_exact xs a).mpr (fun z zIn=>H z (List.mem_append.mpr (.inl zIn)))
  obtain ⟨R⟩ := (lcm_exact ys a).mpr (fun z zIn=>H z (List.mem_append.mpr (.inr zIn)))
  have toB : Nonempty (Integral a b.row) := by
    apply (lcm_exact _ _).mpr
    intro z zIn
    cases List.mem_append.mp zIn with
    | inl I =>
      obtain ⟨U⟩ := (lcm_exact xs _).mp ⟨alias (fun _=>rfl)⟩ z I
      exact ⟨trans U b.left⟩
    | inr I =>
      obtain ⟨U⟩ := (lcm_exact ys _).mp ⟨alias (fun _=>rfl)⟩ z I
      exact ⟨trans U b.right⟩
  obtain ⟨T⟩ := toB
  exact equivalent (lcm_normalized (xs++ys)) (MasonTotalLcmAlgebra.normalized _ _) T (b.least L R)

theorem gcd_flatten (X : List (List Row)) : EqCoeff (gcdf X.flatten) (gcdf (X.map gcdf)) := by
  induction X with
  | nil => exact fun _=>rfl
  | cons xs X ih =>
    intro k
    exact (gcd_append xs X.flatten k).trans (gcd_recode (fun _=>rfl) ih k)

theorem lcm_flatten (X : List (List Row)) : EqCoeff (lcmf X.flatten) (lcmf (X.map lcmf)) := by
  induction X with
  | nil => exact fun _=>rfl
  | cons xs X ih =>
    intro k
    exact (lcm_append xs X.flatten k).trans (MasonTotalLcmAlgebra.recode (fun _=>rfl) ih k)

def cross (f : Row→Row→Row) (xs ys : List Row) : List Row :=
  (xs.map (fun x=>ys.map (f x))).flatten

private theorem fuse (xs : List Row) (f : Row → List Row) (g : List Row → Row) :
    (xs.map f).map g=xs.map (fun x=>g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (g (f x))) ih

/-- GCD of 2 finite LCMs equals the finite LCM of every pairwise GCD. -/
theorem meet (xs ys : List Row) :
    EqCoeff (gcd (lcmf xs) (lcmf ys)) (lcmf (cross gcd xs ys)) := by
  intro k
  have h := lcm_flatten (xs.map (fun x=>ys.map (gcd x))) k
  rw [fuse] at h
  exact (MasonFiniteDistributivity.meet_right xs (lcmf ys) k).trans
    ((MasonFiniteDistributivity.lcm_map_recode xs (fun x=>gcd x (lcmf ys))
        (fun x=>lcmf (ys.map (gcd x))) (fun x=>MasonFiniteDistributivity.meet x ys) k).trans h.symm)

/-- LCM of 2 finite GCDs equals finite GCD of every pairwise LCM. -/
theorem join (xs ys : List Row) :
    EqCoeff (lcm (gcdf xs) (gcdf ys)) (gcdf (cross lcm xs ys)) := by
  intro k
  have h := gcd_flatten (xs.map (fun x=>ys.map (lcm x))) k
  rw [fuse] at h
  exact (MasonFiniteDistributivity.join_right xs (gcdf ys) k).trans
    ((MasonFiniteDistributivity.gcd_map_recode xs (fun x=>lcm x (gcdf ys))
        (fun x=>gcdf (ys.map (lcm x))) (fun x=>MasonFiniteDistributivity.join x ys) k).trans h.symm)

#print axioms gcd_append
#print axioms lcm_append
#print axioms gcd_flatten
#print axioms lcm_flatten
#print axioms meet
#print axioms join
end CoefficientPole.MasonFiniteRectangle
