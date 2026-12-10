import Lean

namespace ProofBridge.AllLength

inductive CertifiedPath (h : Nat → Int) : Nat → Nat → Int → Prop where
  | nil (u : Nat) : CertifiedPath h u u 0
  | cons {u v z : Nat} {w tail : Int} :
      h u + w ≤ h v → CertifiedPath h v z tail → CertifiedPath h u z (w + tail)

theorem path_weight {h : Nat → Int} {u v : Nat} {w : Int}
    (cert : CertifiedPath h u v w) : h u + w ≤ h v := by
  induction cert with
  | nil => omega
  | cons edge _ ih => omega

theorem sweep_budget {h : Nat → Int} {first last : Nat} {w : Int}
    (p : CertifiedPath h first last w) (h0 : h first = 0) (h2 : h last = 2) :
    w ≤ 2 := by
  have H := path_weight p
  omega

theorem radiusThree (m N : Int) (h : 6*m - 2*N ≤ 2) : 3*m - 1 ≤ N := by omega
theorem radiusFour (m N k : Int) (nk : N = 2*m+k)
    (h : 10*m - 4*N ≤ 2) : m-1 ≤ 2*k := by omega

theorem radiusFive (m N k : Int) (nk : N = 2*m+k)
    (h : 14*m - 6*N ≤ 2) : m-1 ≤ 3*k := by omega

-- cap stands for k*(R-2); pairing and geometric claims are assumptions.
theorem oneSidedBudget (L a b p e q z m k cap : Int)
    (hb : 0 ≤ b) (hk : k = L+a+b) (hp : p ≤ z)
    (junction : L ≤ p+a+e+b) (radiusDebt : 2*a+3*b ≤ q)
    (defect : cap+k+1-m = q+z+e) : m ≤ cap+1 := by omega

-- Enclosure scale cancels; only separation arithmetic is encoded.
theorem excludeGardner (n d : Int) (hd : 0 < d)
    (lo : 7*d < 5*n) (hi : n < 4*d) :
    4*n ≠ 5*d ∧ n ≠ 5*d := by omega

#print axioms path_weight
#print axioms sweep_budget
#print axioms radiusThree
#print axioms radiusFour
#print axioms radiusFive
#print axioms oneSidedBudget
#print axioms excludeGardner

end ProofBridge.AllLength
