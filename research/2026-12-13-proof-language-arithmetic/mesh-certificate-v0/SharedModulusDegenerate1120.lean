import SharedModulusCertificate1110
import SignedOrderCore
set_option autoImplicit false
namespace SharedModulusDegenerate1120
open SharedModulusCertificate1110 (Glued)

private theorem eq_of_diff {a b : Int} (p : a-b=0) : a=b := by
  have c := congrArg (fun t=>t+b) p
  change (a-b)+b=0+b at c
  rw [Int.sub_eq_add_neg,PairArithmetic.asc,PairArithmetic.comm (-b) b,
    PairArithmetic.inverse,Int.add_zero,(PairArithmetic.comm 0 b).trans (Int.add_zero b)] at c
  exact c

theorem zero_exact (a b x : Int) : Glued 0 0 a b x ↔ x=a ∧ x=b := by
  unfold Glued
  constructor
  · rintro ⟨⟨_,P⟩,⟨_,Q⟩⟩
    rw [PairArithmetic.zeroTimes] at P Q
    exact ⟨eq_of_diff P,eq_of_diff Q⟩
  · rintro ⟨P,Q⟩
    exact ⟨⟨0,by rw [P,PairArithmetic.diag,PairArithmetic.zeroTimes]⟩,⟨0,by rw [Q,PairArithmetic.diag,PairArithmetic.zeroTimes]⟩⟩

/-- A zero modulus is literal equality, so the exact gluing theorem
    never needs a nonzero shared modulus. -/
theorem all_common {d u v s t a b : Int} (e : u*s+v*t=1) :
    (d ∣ (b-a)) ↔ ∃ x, Glued (d*u) (d*v) a b x ∧
      ∀ y, Glued (d*u) (d*v) a b y ↔ (d*u*v ∣ (y-x)) := by
  by_cases D : d=0
  · subst d
    simp only [PairArithmetic.zeroTimes]
    constructor
    · rintro ⟨k,K⟩
      rw [PairArithmetic.zeroTimes] at K
      have E : a=b := (eq_of_diff K).symm
      refine ⟨a,(zero_exact _ _ _).mpr ⟨rfl,E⟩,fun y=>⟨?_,?_⟩⟩
      · intro Y
        have z := ((zero_exact _ _ _).mp Y).1
        exact ⟨0,by rw [z,PairArithmetic.diag,PairArithmetic.zeroTimes]⟩
      · rintro ⟨r,R⟩
        rw [PairArithmetic.zeroTimes] at R
        have z : y=a := eq_of_diff R
        exact (zero_exact _ _ _).mpr ⟨z,z.trans E⟩
    · rintro ⟨x,X,_⟩
      obtain ⟨A,B⟩ := (zero_exact _ _ _).mp X
      exact ⟨0,by rw [←A,←B,PairArithmetic.diag,PairArithmetic.zeroTimes]⟩
  · exact SharedModulusCertificate1110.glued_iff D e

#print axioms zero_exact
#print axioms all_common
end SharedModulusDegenerate1120
