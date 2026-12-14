import JoinAudit
import CutAddition
set_option autoImplicit false
namespace JoinAudit
open ModulusZone RelationalTail
variable {A B W : Family}

def Rejoins (A B W : Family) := ∀ (n : Nat) (k : Int), 0<k →
  ∃ x y z, Late A n x ∧ Late B n y ∧ Late W n z ∧
      ¬Sep k (plus x y) z ∧ ¬Sep k z (plus x y)

theorem add_iff (a : Supply A) (b : Supply B) (w : Supply W)
    (c : Cauchy A) (d : Cauchy B) (e : Cauchy W) :
    Rejoins A B W ↔ (∀ p, Lower W p ↔
      ∃ q r, Lower A q ∧ Lower B r ∧ RelationalTail.lt p (plus q r)) := by
  have i := close_iff (sum_supply a b) w (sum_cauchy c d) e
  constructor
  · intro h p
    have g : OftenClose (sumName A B) W := by
      intro n k hk
      obtain ⟨x,y,z,l,r,t,u,v⟩ := h n k hk
      exact ⟨plus x y,z,sum_late.mpr ⟨x,y,l,r,rfl⟩,t,u,v⟩
    exact (i.mp g p).symm.trans (lower_sum a c p)
  · intro h n k hk
    have g := i.mpr (fun p => (lower_sum a c p).trans (h p).symm)
    obtain ⟨s,z,l,r,u,v⟩ := g n k hk
    obtain ⟨x,y,t,f,rfl⟩ := sum_late.mp l
    exact ⟨x,y,z,t,f,r,u,v⟩

-- A single exact triple at every cutoff already supplies all three families.
theorem exact_add (c : Cauchy A) (d : Cauchy B) (e : Cauchy W)
    (h : ∀ n, ∃ x y, Late A n x ∧ Late B n y ∧ Late W n (plus x y)) :
    ∀ p, Lower W p ↔ ∃ q r, Lower A q ∧ Lower B r ∧ RelationalTail.lt p (plus q r) := by
  have a : Supply A := by
    intro n
    obtain ⟨x,_,l,_⟩ := h n
    exact ⟨x,l⟩
  have b : Supply B := by
    intro n
    obtain ⟨_,y,_,r,_⟩ := h n
    exact ⟨y,r⟩
  have w : Supply W := by
    intro n
    obtain ⟨x,y,_,_,t⟩ := h n
    exact ⟨plus x y,t⟩
  have i := exact_enough (sum_supply a b) w (sum_cauchy c d) e
  have g : ∀ p, Lower (sumName A B) p ↔ Lower W p := by
    apply i
    intro n
    obtain ⟨x,y,l,r,t⟩ := h n
    exact ⟨plus x y,plus x y,sum_late.mpr ⟨x,y,l,r,rfl⟩,t,rfl⟩
  exact fun p => (g p).symm.trans (lower_sum a c p)

#print axioms add_iff
#print axioms exact_add
end JoinAudit
