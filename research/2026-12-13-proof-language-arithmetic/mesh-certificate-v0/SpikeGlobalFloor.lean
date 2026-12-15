import SpikeBallot
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
open Spike.Stack.Twin.Stair.Binary

theorem matrix_lpo (m : Principle) : DataLPO := by
  intro P d
  let b : Nat → Nat → Bool := fun _ j => (scan d (j+1)).isSome
  rcases m b with r|c
  · obtain ⟨j,u⟩ := r 0
    rcases checked d (j+1) with ⟨e,_⟩ | ⟨i,_,_,p,_⟩
    · change (scan d (j+1)).isSome=true at u
      rw [e] at u
      cases u
    · exact .inl ⟨i,p⟩
  · apply Or.inr
    rintro ⟨i,p⟩
    obtain ⟨_,j,h,u⟩ := c i
    change (scan d (j+1)).isSome=false at u
    rcases checked d (j+1) with ⟨_,v⟩ | ⟨_,e,_,_⟩
    · exact v i (Nat.lt_succ_of_le h) p
    · rw [e] at u
      cases u

theorem global_address_price_floor (h : Promote) : Factor :=
  factor (matrix_lpo (global_iff.mp h))

#print axioms matrix_lpo
#print axioms global_address_price_floor
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
