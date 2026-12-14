import RationalSlope
set_option autoImplicit false
namespace RationalMesh
open MeshNames TaggedAgreement

-- Both endpoints use the very same finite grid and height encoding.
theorem increment_is_local (I : Input) (d : Nat) (pre p : List Cell) :
    tagged (grid (I.value d) d) 0 (pre++p) -
      tagged (grid (I.value d) d) 0 pre =
    tagged (grid (I.value d) d) (span pre) p := by
  rw [tagged_append,Nat.zero_add]
  omega

theorem exact_prefix_secant (I : Input) (d : Nat) (pre p : List Cell)
    (hp : 0<span p) :
    (average I d (span pre) p hp).num =
      tagged (grid (I.value d) d) 0 (pre++p) -
      tagged (grid (I.value d) d) 0 pre :=
  (increment_is_local I d pre p).symm

def rawSecant (I : Input) (d : Nat) (pre p : List Cell) (hs : 0<span p) : Fraction :=
  ⟨tagged (grid (I.value d) d) 0 (pre++p) -
      tagged (grid (I.value d) d) 0 pre,
    span p * prefixDen (I.value d) d,Nat.mul_pos hs (prefixDen_pos _ _)⟩

theorem rawSecant_eq (I : Input) (d : Nat) (pre p : List Cell) (hs : 0<span p) :
    rawSecant I d pre p hs=average I d (span pre) p hs := by
  unfold rawSecant average
  rw [increment_is_local]

theorem raw_prefix_limit (I : Input) (c d : Nat) (hc : c≤d) (hd : 0<d)
    (D : Nat → Nat) (C : Nat → Nat) (P W : Nat → List Cell) (cap : Nat → Nat)
    (pos : ∀ i, 0<D i) (span_pos : ∀ i, 0<span (W i))
    (validW : ∀ i, valid (cap i) (W i))
    (inGrid : ∀ i, span (P i)+span (W i)≤D i)
    (left : ∀ i, span (P i)≤C i)
    (right : ∀ i, C i≤span (P i)+span (W i))
    (align : ∀ i, C i*d=c*D i)
    (shrinks : ∀ k, ∃ n, ∀ i, n≤i → k*(I.rate*span (W i))≤D i) :
    ∀ k, ∃ n, ∀ i, n≤i → close k (rawSecant I (D i) (P i) (W i) (span_pos i)) (I.value d c) := by
  intro k
  obtain ⟨n,b⟩ := shrinks k
  refine ⟨n,fun i hi => ?_⟩
  rw [rawSecant_eq]
  have center : C i≤D i := Nat.le_trans (right i) (inGrid i)
  apply close_replace_center k _ (I.value (D i) (C i))
  · exact I.coherent _ _ _ _ (pos i) hd center hc (align i)
  · exact short_secant I (D i) (span (P i)) k (cap i) (pos i) (W i) (validW i)
      (span_pos i) (C i) center (left i) (right i) (b i hi)

#print axioms raw_prefix_limit
end RationalMesh
