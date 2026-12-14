import SuffixLaminar
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Exact finite physical-suffix test. Consult at most two explicitly
   computed suffixes per length, not every word over the radix. -/
namespace FreeProofAction.SuffixPanel
open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open SuffixCount (count computed core)
open SuffixWitness (Accept digits need digits_ok)
open SuffixStop (Stable stationary)
open RadixPhase (Letter)
open ActionPrimes (rank rank_iff)
open VisibleSuffix (forward reflect_hit Lt)
variable {r d : Body} {j k : Nat}

theorem bounded_core (r d : Body) (n t : Nat) (l : rank (core r d n) ≤ t) :
    Stable r d (n+t) := by
  induction t generalizing n with
  | zero =>
    obtain ⟨a,e⟩ := SuffixLayer.gap (computed r d n) (computed ..)
    have b := (rank_iff (core r d (n+1)) (core r d n)).mp ⟨a,(splice_comm ..).trans e⟩
    have g := Nat.le_antisymm (Nat.le_trans l (Nat.zero_le _)) b
    exact (SuffixDecode.unrank _).symm.trans
      ((congrArg PrimeOrbit.body g).trans (SuffixDecode.unrank _))
  | succ t ih =>
    obtain ⟨a,e⟩ := SuffixLayer.gap (computed r d n) (computed ..)
    have b := (rank_iff (core r d (n+1)) (core r d n)).mp ⟨a,(splice_comm ..).trans e⟩
    rcases Nat.eq_or_lt_of_le b with z|z
    · have g : Stable r d n := (SuffixDecode.unrank _).symm.trans
        ((congrArg PrimeOrbit.body z.symm).trans (SuffixDecode.unrank _))
      exact (stationary g (Nat.le_add_right _ _)).2
    rw [Nat.add_comm t 1, ←Nat.add_assoc]
    exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le z l))

theorem last_core (r d : Body) : Stable r d (rank d) := by
  have g := bounded_core r d 0 (rank d) (by rw [SuffixStop.zeroth]; exact Nat.le_refl _)
  rw [Nat.zero_add] at g
  exact g

variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (sep : Separates s p) (tight : count r d 0 j=k+1)

def candidate (_s : Ready r d j) (a : Label r d j) (n : Nat) :=
  digits r n (need r d (SuffixDecode.decode r d j a) n)

-- When a suffix hits A, replace it with one of the computed candidates
-- for A. The acceptance set is unchanged, even for much longer words.
theorem physical_reduce (a : Label r d j) (w : List (Letter r))
    (g : Accept s a w) :
    ∃ n : Fin (rank d+1), ∀ c, flag s (candidate s a n.val) c=flag s w c := by
  let x := SuffixDecode.decode r d j a
  have f (n : Nat) (l : n ≤ rank d)
      (e : core r d n=core r d w.length)
      (m : Lt (need r d x n) (VisibleSuffix.width r n)) :
      ∃ n : Fin (rank d+1), ∀ c, flag s (candidate s a n.val) c=flag s w c := by
    obtain ⟨h,b⟩ := digits_ok m
    have ga := (reads s a _).mp g
    have ha := SuffixWitness.hit (x:=x) (d:=d) _ h b
    refine ⟨⟨n,Nat.lt_succ_of_le l⟩,?_⟩
    intro c
    apply sameBool
    apply Iff.trans (passes ..)
    apply Iff.trans _ (passes ..).symm
    apply Iff.trans (reads ..)
    apply Iff.trans _ (reads ..).symm
    constructor
    · intro u
      have v := reflect_hit (computed r d n) _ h ha u
      rw [e] at v
      exact (forward (computed ..) v w (Nat.le_refl _)).mp ga
    intro u
    have v := reflect_hit (computed ..) w rfl ga u
    rw [←e] at v
    exact (forward (computed ..) v _ (Nat.le_of_eq h.symm)).mp ha
  rcases Nat.le_total w.length (rank d) with h|h
  · apply f _ h rfl
    obtain ⟨y,z⟩ := SuffixWitness.least x w ((reads s a w).mp g)
    exact prefix_trans_body ⟨y,congrArg Body.app z⟩
      ((VisibleSuffix.interval r w.length _).mp ⟨w,rfl,rfl⟩)
  apply f (rank d) (Nat.le_refl _) (stationary (last_core r d) h).1.symm
  obtain ⟨y,z⟩ := SuffixWitness.narrow r d x (rank d)
  exact prefix_trans_body ⟨y,congrArg Body.app z⟩ (SuffixMachine.valid r d)

#print axioms bounded_core
#print axioms last_core
#print axioms physical_reduce
-- Fix any one edge of the owner tree. A checker must hit one
-- endpoint and miss the other, so two anchors suffice for all sizes.
def anchors (sep : Separates s p) (tight : count r d 0 j=k+1)
    (u : Fin k) (b : Bool) :=
  let a := owner s p sep tight (some u)
  if b then a else parent s p sep tight a

include sep tight in
theorem physical_iff (u : Fin k) :
    (∃ w, Protects s p (flag s w)) ↔
    ∃ b : Bool, ∃ n : Fin (rank d + 1),
      Protects s p (flag s (candidate s (anchors s p sep tight u b) n.val)) := by
  constructor
  · rintro ⟨w,h⟩
    let a := owner s p sep tight (some u)
    have z := color s p sep tight _ h a u (owner_code ..)
    have l : ∃ b, Accept s (anchors s p sep tight u b) w := by
      cases e : flag s w (parent s p sep tight a) with
      | true => exact ⟨false,(passes ..).mp e⟩
      | false => rw [e] at z;exact ⟨true,(passes ..).mp z⟩
    obtain ⟨b,hit⟩ := l
    obtain ⟨n,g⟩ := physical_reduce s _ w hit
    refine ⟨b,n,?_⟩
    intro x y i t
    rw [g,g]
    exact h x y i t
  rintro ⟨b,n,h⟩
  exact ⟨_,h⟩

#print axioms anchors
#print axioms physical_iff
end FreeProofAction.SuffixPanel
