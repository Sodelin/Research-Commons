import SuffixParity
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Coprime radix and divisor: no physical suffix can hit two different
   labels. Every tight panel leaves exactly one unobserved label.
   Appending its shortest accepted suffix realizes the extra check bit,
   without repeating the panel. -/
namespace FreeProofAction.SuffixPanel
open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open SuffixCount (count computed)
open SuffixWitness (Accept)
open RadixPhase (Letter)
open VisibleSuffix (forward reflect_hit)
variable {r d : Body} {j k : Nat}
variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (sep : Separates s p) (tight : count r d 0 j=k+1)
variable (cp : RadixReader.Coprime r d)

include cp in
theorem singleton (w : List (Letter r)) (a c : Label r d j)
    (h : Accept s a w) (g : Accept s c w) : a=c := by
  have l := reflect_hit (computed r d w.length) w rfl ((reads s a w).mp h) ((reads s c w).mp g)
  rw [(SuffixStop.stationary (SuffixStop.coprime cp) (Nat.zero_le w.length)).1] at l
  apply (SuffixRelabel.identity s a).symm.trans
  apply (SuffixRelabel.unique s s a c).mp
  intro v
  exact (reads s a v).trans ((forward (computed ..) l v (Nat.zero_le _)).trans (reads s c v).symm)

include cp sep tight in
theorem star (a : Label r d j) (u : Fin k) (e : panelCode s p a=some u) :
    parent s p sep tight a=owner s p sep tight none := by
  have f := (inspect_iff ..).mp (step s p sep tight a u e).2.1
  apply Eq.symm
  apply (best_iff ..).mp
  intro v _ h
  have t := (positive ..).mpr h
  rw [f v] at t
  have g := (erase_yes ..).mp t
  exact (step s p sep tight a u e).2.2 (singleton s cp _ _ _ h g.2)

def extra (sep : Separates s p) (tight : count r d 0 j=k+1) :=
  probe s (owner s p sep tight none)

def flag (w : List (Letter r)) (a : Label r d j) :=
  bits s (fun _ : Fin 1=>w) a ⟨0,Nat.zero_lt_one⟩

include cp sep tight in
theorem realized (a : Label r d j) :
    flag s (extra s p sep tight) a = parity true (bits s p a) := by
  let z := owner s p sep tight none
  have hit : Accept s z (extra s p sep tight) := (first_hit s z).1
  have h : weight s p z=0 := (root_iff s p sep tight z).mp rfl
  change flag _ _ _=alternate _ (weight s p a)
  cases e : panelCode s p a with
  | none =>
    have g : a=z := (code_owner s p sep tight a).symm.trans (congrArg (owner s p sep tight) e)
    rw [g,h]
    exact (positive ..).mpr hit
  | some u =>
    rw [decreases s p sep tight a u e,star s p sep tight cp a u e,h]
    cases l : flag s (extra s p sep tight) a with
    | false => rfl
    | true =>
      unfold flag at l
      have g := singleton s cp _ _ _ ((positive ..).mp l) hit
      have f := (congrArg (panelCode s p) g).trans (owner_code s p sep tight none)
      rw [e] at f
      nomatch f

include cp sep tight in
theorem suffix_protection :
    Protects s p (flag s (extra s p sep tight)) :=
  (unique_parity s p sep tight _).mpr ⟨true,realized s p sep tight cp⟩

include sep tight in
theorem fresh (v : Fin k) : extra s p sep tight ≠ p v := by
  intro e
  let z := owner s p sep tight none
  have h : Accept s z (extra s p sep tight) := (first_hit s z).1
  rw [e] at h
  exact ((best_iff s p sep tight z none).mpr rfl) v v.isLt h

-- Nonempty minimum panel retained: *one* extra suffix suffices and
-- zero cannot work, even if D is much bigger than two.
include cp sep tight in
theorem exact_extra (nonempty : 0<k) :
    (¬Protects s p (fun _=>false)) ∧
    ∃ w, (∀ v, w≠p v) ∧ Protects s p (flag s w) :=
  ⟨necessary s p sep tight nonempty _,extra s p sep tight,
    fresh s p sep tight,suffix_protection s p sep tight cp⟩

#print axioms singleton
#print axioms star
#print axioms realized
#print axioms suffix_protection
#print axioms fresh
#print axioms exact_extra
end FreeProofAction.SuffixPanel
