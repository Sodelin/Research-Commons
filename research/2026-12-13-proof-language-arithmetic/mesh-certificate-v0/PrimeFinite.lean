import PrimeOrbit
set_option autoImplicit false
namespace FreeProofAction.PrimeOrbit
open ActionPrimes

private theorem scan (n : Nat) (g : Nat → Nat) (v : Nat) :
    (∃ i, i ≤ n ∧ g i = v) ∨ (∀ i, i ≤ n → g i ≠ v) := by
  induction n with
  | zero =>
    by_cases e : g 0 = v
    · exact .inl ⟨0,Nat.le_refl _,e⟩
    · exact .inr (fun i h => by rw [Nat.eq_zero_of_le_zero h]; exact e)
  | succ n ih =>
    rcases ih with ⟨i,h,e⟩ | q
    · exact .inl ⟨i,Nat.le_succ_of_le h,e⟩
    by_cases e : g (n+1) = v
    · exact .inl ⟨n+1,Nat.le_refl _,e⟩
    right
    intro i h
    rcases Nat.eq_or_lt_of_le h with l | l
    · rw [l]; exact e
    exact q i (Nat.le_of_lt_succ l)

-- Constructive finite pigeonhole on the first n+1 readings only.
theorem pigeon (n : Nat) (g : Nat → Nat) (b : ∀ i, i ≤ n → g i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ g i = g j := by
  induction n generalizing g with
  | zero => exact False.elim (Nat.not_lt_zero _ (b 0 (Nat.le_refl _)))
  | succ n ih =>
    rcases scan n g (g (n+1)) with ⟨i,h,e⟩ | diff
    · exact ⟨i,n+1,Nat.succ_le_succ h,Nat.le_refl _,e⟩
    let fold := fun i => if g i = n then g (n+1) else g i
    have small (i : Nat) (hi : i ≤ n) : fold i < n := by
      unfold fold
      split
      next e =>
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (b _ (Nat.le_refl _)))
          (fun l => diff i hi (e.trans l.symm))
      next e =>
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (b _ (Nat.le_succ_of_le hi))) e
    obtain ⟨i,j,h,k,e⟩ := ih fold small
    refine ⟨i,j,h,Nat.le_succ_of_le k,?_⟩
    unfold fold at e
    split at e <;> split at e
    · next l r => exact l.trans r.symm
    · exact False.elim (diff j k e.symm)
    · exact False.elim (diff i (Nat.le_trans (Nat.le_of_lt h) k) e)
    · exact e

def body : Nat → Body
  | 0 => .x
  | n+1 => .app (body n)

private theorem gap {i j : Nat} (h : i < j) : ∃ d, splice (.app d) (body i) = body j := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | l
    · exact ⟨.x,by rw [e]; rfl⟩
    obtain ⟨d,g⟩ := ih l
    exact ⟨.app d,congrArg Body.app g⟩

variable {A : Type} {n : Nat}
-- The cardinal bound need hold only for this finite initial orbit segment.
theorem initial (f : A → A) (x : A) (code : Nat → Fin n)
    (faithful : ∀ i j, i < j → j ≤ n → code i = code j →
        interpret f x (body i) = interpret f x (body j)) :
    ∃ i j d, i < j ∧ j ≤ n ∧ splice (.app d) (body i) = body j ∧
      interpret f x (splice (.app d) (body i)) = interpret f x (body i) := by
  obtain ⟨i,j,h,k,e⟩ := pigeon n (fun i => (code i).val) (fun _ _ => Fin.isLt _)
  obtain ⟨d,z⟩ := gap h
  exact ⟨i,j,d,h,k,z,(congrArg (interpret f x) z).trans (faithful i j h k (Fin.ext e)).symm⟩

theorem loops (f : A → A) (x : A) (code : A → Fin n)
    (faithful : ∀ y z, code y = code z → y = z) :
    ∃ i j d, i < j ∧ j ≤ n ∧ splice (.app d) (body i) = body j ∧
      interpret f x (splice (.app d) (body i)) = interpret f x (body i) := by
  exact initial f x (fun i => code (interpret f x (body i))) (fun _ _ _ _ => faithful _ _)

theorem beyond (f : A → A) (x : A) (code : A → Fin n)
    (faithful : ∀ y z, code y = code z → y = z) (b : Body) :
    ∃ p d, PrefixLE b p ∧ PrefixLE b (expanded p d) ∧ Atom p ∧ ¬Atom (expanded p d) ∧
      interpret f x (expanded p d) = interpret f x p := by
  obtain ⟨_,_,d,_,_,_,e⟩ := loops f x code faithful
  obtain ⟨p,c⟩ := collision e b
  exact ⟨p,d,c⟩

theorem impossible (f : A → A) (x : A) (code : A → Fin n)
    (faithful : ∀ y z, code y = code z → y = z) (P : A → Prop) (b : Body) :
    ¬∀ a, PrefixLE b a → (P (interpret f x a) ↔ Atom a) := by
  intro c
  obtain ⟨p,d,hp,hq,pr,co,e⟩ := beyond f x code faithful b
  exact co ((c _ hq).mp (e.symm ▸ (c _ hp).mpr pr))

-- Decidable output lets us select an actual bad input constructively.
theorem wrong (f : A → A) (x : A) (code : A → Fin n)
    (faithful : ∀ y z, code y = code z → y = z) (read : A → Bool) (b : Body) :
    ∃ a, PrefixLE b a ∧ ((Atom a ∧ read (interpret f x a) = false) ∨
      (¬Atom a ∧ read (interpret f x a) = true)) := by
  obtain ⟨p,d,hp,hq,pr,co,e⟩ := beyond f x code faithful b
  cases h : read (interpret f x p) with
  | false => exact ⟨p,hp,.inl ⟨pr,h⟩⟩
  | true => exact ⟨_,hq,.inr ⟨co,(congrArg read e).trans h⟩⟩

#print axioms pigeon
#print axioms initial
#print axioms wrong
#print axioms loops
#print axioms beyond
#print axioms impossible
end FreeProofAction.PrimeOrbit
