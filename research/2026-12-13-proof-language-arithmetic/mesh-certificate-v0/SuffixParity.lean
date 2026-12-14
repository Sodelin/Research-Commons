import SuffixPanelTree
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Systematic transmission: leave all physical suffix-test answers
   unchanged. Append a single *derived* bit. Its polarity may vary,
   but on valid rows every working check bit must alternate with depth.
   Detection only. -/
namespace FreeProofAction.SuffixPanel
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open SuffixCount (count)
open RadixPhase (Letter)
variable {r d : Body} {j k : Nat}
variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (sep : Separates s p) (tight : count r d 0 j=k+1)

def toggle (b : Fin k → Bool) (u v : Fin k) :=
  if v=u then !(b v) else b v

def alternate (z : Bool) : Nat → Bool
  | 0 => z
  | n+1 => !(alternate z n)

def parity (z : Bool) (b : Fin k → Bool) := alternate z (total b k (Nat.le_refl _))

theorem toggle_up {b : Fin k → Bool} {u : Fin k} (e : b u=false) :
    toggle b u u=true ∧ ∀ v, b v=erase (toggle b u) u v := by
  refine ⟨by rw [toggle,if_pos rfl,e];rfl,?_⟩
  intro v
  by_cases h : v=u
  · rw [h,erase,if_pos rfl,e]
  rw [erase,if_neg h,toggle,if_neg h]

theorem toggle_down {b : Fin k → Bool} {u : Fin k} (e : b u=true) :
    ∀ v, toggle b u v=erase b u v := by
  intro v
  by_cases h : v=u
  · rw [h,erase,toggle,if_pos rfl,if_pos rfl,e];rfl
  rw [erase,toggle,if_neg h,if_neg h]

theorem toggle_parity (z : Bool) (b : Fin k → Bool) (u : Fin k) :
    parity z (toggle b u)= !(parity z b) := by
  unfold parity
  cases e : b u with
  | false =>
    obtain ⟨h,g⟩ := toggle_up e
    rw [remove_one _ _ _ h g k (Nat.le_refl _) u.isLt,alternate]
  | true =>
    rw [remove_one _ _ _ e (toggle_down e) k (Nat.le_refl _) u.isLt,alternate,Bool.not_not]

-- Compare the attested bit with the payload before replaying the panel.
def checked (sep : Separates s p) (tight : count r d 0 j=k+1)
    (z : Bool) (b : Fin k → Bool) (tag : Bool) :=
  if parity z b=tag then inspect s p sep tight b else none

include sep tight in
theorem checked_iff (a : Label r d j) (z : Bool) (b : Fin k → Bool) (tag : Bool) :
    checked s p sep tight z b tag=some a ↔ ValidBits s p a b ∧ parity z b=tag := by
  unfold checked
  split
  · next e => exact ⟨fun h=>⟨(inspect_iff ..).mp h,e⟩,fun h=>(inspect_iff ..).mpr h.1⟩
  · next e => exact ⟨fun g=>(nomatch g),fun h=>False.elim (e h.2)⟩

include sep tight in
theorem transmission (z : Bool) (a : Label r d j) :
    let b := bits s p a
    let t := parity z b
    checked s p sep tight z b t=some a ∧
    checked s p sep tight z b (!t)=none ∧
    ∀ u, checked s p sep tight z (toggle b u) t=none := by
  refine ⟨(checked_iff ..).mpr ⟨fun _=>rfl,rfl⟩,?_,?_⟩
  · unfold checked
    exact if_neg (fun e=>(Bool.eq_not_self _).mp e)
  intro u
  unfold checked
  rw [toggle_parity]
  exact if_neg (fun e=>(Bool.eq_not_self _).mp e.symm)

-- Two genuine rows differing in one payload bit must be assigned
-- different check bits. With a fixed payload, the tag bit by itself
-- cannot turn one genuine codeword into another, by separation.
def Protects (tag : Label r d j → Bool) :=
  ∀ a c u, ValidBits s p c (toggle (bits s p a) u) → tag c ≠ tag a

theorem safe (z : Bool) : Protects s p (fun a=>alternate z (weight s p a)) := by
  intro a c u h
  have e := tally_eq (toggle (bits s p a) u) (bits s p c) k (Nat.le_refl _) (fun i _=>h i)
  change parity z (bits s p c) ≠ parity z (bits s p a)
  have g : parity z (bits s p c)=parity z (toggle (bits s p a) u) := congrArg (alternate z) e
  rw [g,toggle_parity]
  exact fun w=>(Bool.eq_not_self _).mp w.symm

include sep tight in
theorem necessary (nonempty : 0<k) (z : Bool) : ¬ Protects s p (fun _=>z) := by
  obtain ⟨a,c,u,_,t,e⟩ := corruption s p sep tight nonempty
  have l := (inspect_iff ..).mp e
  exact fun h=>h a c u (fun v=>(l v).trans (toggle_down t v).symm) rfl

include sep tight in
theorem color (tag : Label r d j → Bool) (h : Protects s p tag)
    (a : Label r d j) (u : Fin k) (e : panelCode s p a=some u) :
    tag a= !(tag (parent s p sep tight a)) := by
  obtain ⟨g,l,_⟩ := step s p sep tight a u e
  have b := (inspect_iff ..).mp l
  have n := h a (parent s p sep tight a) u (fun v=>(b v).trans (toggle_down g v).symm)
  cases t : tag a <;> cases q : tag (parent s p sep tight a) <;>
    first | rfl | exact False.elim (n (q.trans t.symm))

include sep tight in
theorem forced (tag : Label r d j → Bool) (h : Protects s p tag)
    (a : Label r d j) :
    tag a = alternate (tag (owner s p sep tight none)) (weight s p a) := by
  generalize e : weight s p a=m
  induction m generalizing a with
  | zero => exact congrArg tag ((root_iff s p sep tight a).mpr e)
  | succ m ih =>
    cases g : panelCode s p a with
    | none =>
      have f := (code_owner s p sep tight a).symm.trans (congrArg (owner s p sep tight) g)
      have k := ((root_iff s p sep tight a).mp f).symm.trans e
      nomatch k
    | some u =>
      have f := Nat.succ.inj ((decreases s p sep tight a u g).symm.trans e)
      rw [color s p sep tight tag h a u g,ih _ f,alternate]

include sep tight in
theorem unique_parity (tag : Label r d j → Bool) :
    Protects s p tag ↔ ∃ z, ∀ a, tag a = parity z (bits s p a) := by
  refine ⟨fun h=>⟨_,forced s p sep tight tag h⟩,?_⟩
  rintro ⟨z,g⟩ a c u t
  rw [g,g]
  exact safe s p z a c u t

#print axioms toggle_up
#print axioms toggle_down
#print axioms toggle_parity
#print axioms checked_iff
#print axioms transmission
#print axioms safe
#print axioms necessary
#print axioms color
#print axioms forced
#print axioms unique_parity

-- One flipped tag from state c and one flipped payload bit from a
-- produce exactly the same received word. No decoder can always correct.
include sep tight in
theorem ambiguous (nonempty : 0<k) (tag : Label r d j → Bool) (h : Protects s p tag) :
    ∃ a c : Label r d j, ∃ u, a≠c ∧
      (∀ v, bits s p c v=toggle (bits s p a) u v) ∧ tag a= !(tag c) := by
  let u : Fin k := ⟨0,nonempty⟩
  let a := owner s p sep tight (some u)
  have e : panelCode s p a=some u := owner_code ..
  obtain ⟨b,g,n⟩ := step s p sep tight a u e
  have t := (inspect_iff ..).mp g
  exact ⟨a,_,u,fun x=>n x.symm,fun v=>(t v).trans (toggle_down b v).symm,
    color s p sep tight tag h a u e⟩

-- A single *additional suffix* can replace parity precisely when its
-- own response agrees with parity (or its complement) on every state.
include sep tight in
theorem one_more (w : List (Letter r)) :
    Protects s p (fun a=>bits s (fun _ : Fin 1=>w) a ⟨0,Nat.zero_lt_one⟩) ↔
    ∃ z, ∀ a, bits s (fun _ : Fin 1=>w) a ⟨0,Nat.zero_lt_one⟩=parity z (bits s p a) :=
  unique_parity s p sep tight _

#print axioms ambiguous
#print axioms one_more
end FreeProofAction.SuffixPanel
