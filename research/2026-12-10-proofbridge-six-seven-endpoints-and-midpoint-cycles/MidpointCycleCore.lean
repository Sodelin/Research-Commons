import Std
namespace ProofBridge1345

/- Exact arithmetic for the midpoint construction; the finite permutation is
the separately proved explicit cycle on its selected rows. -/
def evenRow (g i : Int) : Int := i*g
def oddRow (g d i : Int) : Int := i*g+d

theorem row_lanes_disjoint (g d i j : Int) (hd : 0<d) (hgd : d<g) :
    evenRow g i ≠ oddRow g d j := by
  intro h
  change i*g = j*g+d at h
  have hdiv : g ∣ d := ⟨i-j, by
    rw [Int.mul_sub, Int.mul_comm g i, Int.mul_comm g j]
    omega⟩
  have := Int.le_of_dvd hd hdiv
  omega

theorem lane_index_injective (g d i j : Int) (hg : 0<g)
    (h : oddRow g d i = oddRow g d j) : i=j := by
  change i*g+d=j*g+d at h
  exact Int.eq_of_mul_eq_mul_right (by omega : g≠0) (by omega)

theorem midpoint_start (g d : Int) : g+d = oddRow g d 0 + g := by
  simp [oddRow, Int.add_comm]

theorem midpoint_odd_step (g d j : Int) :
    oddRow g d j + 2*g = oddRow g d (j+1) + g := by
  simp only [oddRow, Int.add_mul, Int.one_mul]
  have e : 2*g = g+g := by omega
  omega

theorem midpoint_turn (g d m : Int) :
    oddRow g d (m-1) + 2*g = evenRow g m + (g+d) := by
  simp only [oddRow, evenRow, Int.sub_mul, Int.one_mul]
  have e : 2*g = g+g := by omega
  omega

theorem midpoint_even_step (g j : Int) :
    evenRow g j = evenRow g (j-1)+g := by
  simp only [evenRow, Int.sub_mul, Int.one_mul]
  omega

theorem offset_profile (m : Nat) (g d : Int) (hd : 0<d) (hgd : d<g) :
    let t:=g+d
    let pos:= t :: (List.replicate m (0:Int) ++ List.replicate m (2*g))
    let neg:= t :: List.replicate (2*m) g
    pos.count 0=m ∧ neg.count 0=0 ∧ pos.count g=0 ∧ neg.count g=2*m ∧
    pos.count (2*g)=m ∧ neg.count (2*g)=0 ∧ pos.count t=1 ∧ neg.count t=1 := by
  dsimp only
  have n₀ : g+d ≠ 0 := by omega
  have n₁ : g ≠ 0 := by omega
  have n₂ : 2*g ≠ 0 := by omega
  have n₃ : g+d ≠ g := by omega
  have n₄ : 2*g ≠ g := by omega
  have n₅ : g+d ≠ 2*g := by omega
  simp [List.count_cons, List.count_append, List.count_replicate, n₀,n₁,n₂,n₃,n₄,n₅,
    Ne.symm n₀, Ne.symm n₁, Ne.symm n₂, Ne.symm n₃, Ne.symm n₄, Ne.symm n₅]


/-- Integer row-disjointness plus the column test makes the lattice cutoff
strict in the surviving ladder orientation. -/
theorem strict_extra_row_cutoff (m d : Int) (hm : 2≤m) :
    ((m+1 ≤ d ∨ d ≤ -m) ∧ ¬(0 ≤ m+d ∧ m+d ≤ m)) ↔
      (m < d ∨ d < -m) := by omega

end ProofBridge1345
#print axioms ProofBridge1345.row_lanes_disjoint
#print axioms ProofBridge1345.lane_index_injective
#print axioms ProofBridge1345.midpoint_odd_step
#print axioms ProofBridge1345.midpoint_turn
#print axioms ProofBridge1345.offset_profile

#print axioms ProofBridge1345.strict_extra_row_cutoff

