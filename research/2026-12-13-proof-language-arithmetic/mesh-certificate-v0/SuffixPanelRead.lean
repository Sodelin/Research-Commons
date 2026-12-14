import SuffixPanelTight
import SuffixPanelExact
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- An actual executable inverse of the shortest-hit compression.
   No oracle of representatives. Compile by bounded label scans.
   Acceptance of the proposed signature requires a separate exact check. -/
namespace FreeProofAction.SuffixPanel
variable {n k : Nat}

-- Structural bounded search: only the supplied finite domain is searched.
def seek (P : Fin n → Prop) (test : ∀ a, Decidable (P a)) :=
  choose P test (fun _=>0) n (Nat.le_refl _)

def find (P : Fin n → Prop) (test : ∀ a, Decidable (P a)) (h : ∃ a, P a) :
    {a : Fin n // P a} :=
  match seek P test with
  | ⟨none,l⟩ => False.elim (h.elim (fun a f=>l a a.isLt f))
  | ⟨some a,l⟩ => ⟨a,l.1⟩

def allCheck (P : Fin n → Prop) (test : ∀ a, Decidable (P a)) :
    Decidable (∀ a, P a) :=
  match seek (fun a=>¬P a) (fun a=>@instDecidableNot _ (test a)) with
  | ⟨none,l⟩ => .isTrue (fun a=>by
      cases test a with
      | isTrue h => exact h
      | isFalse h => exact False.elim (l a a.isLt h))
  | ⟨some a,l⟩ => .isFalse (fun h=>l.1 (h a))

-- Slot owner is independent of any tie-breaking for shortest hits:
-- saturation and locking leave no room for ties.
def lookup (encode : Fin n → Option (Fin k))
    (inj : ∀ a b, encode a = encode b → a=b) (tight : n=k+1)
    (o : Option (Fin k)) :=
  find (fun a=>encode a=o) (fun _=>by infer_instance) (full encode inj tight o)

open SuffixRelabel (Label)
open SuffixSharp (Ready)
open SuffixWitness (Accept)
open RadixPhase (Letter)
open SuffixCount (count)
variable {r d : Body} {j : Nat}
variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (sep : Separates s p) (tight : count r d 0 j=k+1)

theorem inject_code (h : Separates s p) : ∀ a b, panelCode s p a=panelCode s p b → a=b :=
  code_injective _ (fun a v=>testLabel s a (p v)) _ (locked s p) h

def owner (sep : Separates s p) (tight : count r d 0 j=k+1)
    (o : Option (Fin k)) : Label r d j :=
  (lookup (panelCode s p) (inject_code s p sep) tight o).val

include sep tight in
theorem owner_code (o : Option (Fin k)) : panelCode s p (owner s p sep tight o)=o :=
  (lookup (panelCode s p) (inject_code s p sep) tight o).property

include sep tight in
theorem code_owner (a : Label r d j) : owner s p sep tight (panelCode s p a)=a :=
  inject_code s p sep _ _ (owner_code s p sep tight _)

def Best (a : Label r d j) (o : Option (Fin k)) :=
  Winner (fun v=>Accept s a (p v)) (fun v=>(p v).length) k o

theorem best_code (a : Label r d j) : Best s p a (panelCode s p a) :=
  code_spec (fun v=>Accept s a (p v)) (fun v=>testLabel s a (p v)) _

include sep tight in
theorem best_iff (a : Label r d j) (o : Option (Fin k)) :
    Best s p a o ↔ owner s p sep tight o=a := by
  let b := owner s p sep tight o
  have g : Best s p b o := by
    have h := best_code s p b
    rw [show panelCode s p b=o from owner_code s p sep tight o] at h
    exact h
  refine ⟨fun h=>sep b a (fun v=>⟨recover _ _ (locked s p) b a o g h v,
    recover _ _ (locked s p) a b o h g v⟩),fun e=>?_⟩
  rw [←e]
  exact g

include sep tight in
theorem no_ties (a : Label r d j) (o q : Option (Fin k))
    (u : Best s p a o) (v : Best s p a q) : o=q := by
  have e := ((best_iff s p sep tight a o).mp u).trans ((best_iff s p sep tight a q).mp v).symm
  exact (owner_code s p sep tight o).symm.trans
    ((congrArg (panelCode s p) e).trans (owner_code s p sep tight q))

#print axioms find
#print axioms allCheck
#print axioms lookup
#print axioms inject_code
#print axioms owner
#print axioms owner_code
#print axioms code_owner
#print axioms best_code
#print axioms best_iff
#print axioms no_ties

-- A raw word of k bits need not describe any label. Read the shortest
-- positive bit (none for an all-negative report), decode a candidate
-- via the owner table, then replay every answer before accepting it.
def bits (a : Label r d j) (v : Fin k) : Bool :=
  @decide _ (testLabel s a (p v))

theorem positive (a : Label r d j) (v : Fin k) :
    bits s p a v=true ↔ Accept s a (p v) := by
  unfold bits
  cases testLabel s a (p v) with
  | isTrue h => exact ⟨fun _=>h,fun _=>rfl⟩
  | isFalse h => exact ⟨fun e=>(nomatch e),fun t=>False.elim (h t)⟩

def ValidBits (a : Label r d j) (b : Fin k → Bool) :=
  ∀ v, bits s p a v = b v

def shortestBit (b : Fin k → Bool) : Option (Fin k) :=
  code (fun v=>b v=true) (fun _=>by infer_instance) (fun v=>(p v).length)

theorem best_bit (a : Label r d j) (b : Fin k → Bool) (h : ValidBits s p a b) :
    Best s p a (shortestBit p b) := by
  have u (v : Fin k) : b v=true ↔ Accept s a (p v) := by
    rw [←h v];exact positive s p a v
  have g : Winner (fun v=>b v=true) (fun v=>(p v).length) k (shortestBit p b) :=
    by unfold shortestBit; exact code_spec ..
  cases e : shortestBit p b with
  | none =>
    rw [e] at g
    exact fun v l t=>g v l ((u v).mpr t)
  | some i =>
    rw [e] at g
    exact ⟨(u i).mp g.1,fun v l t=>g.2 v l ((u v).mpr t)⟩

def propose (sep : Separates s p) (tight : count r d 0 j=k+1)
    (b : Fin k → Bool) : Label r d j :=
  owner s p sep tight (shortestBit p b)

include sep tight in
theorem from_valid (a : Label r d j) (b : Fin k → Bool) (h : ValidBits s p a b) :
    propose s p sep tight b=a :=
  (best_iff s p sep tight a _).mp (best_bit s p a b h)

def validate (b : Fin k → Bool) (a : Label r d j) : Option (Label r d j) :=
  match allCheck (fun v=>bits s p a v=b v) (fun _=>by infer_instance) with
  | .isTrue _ => some a
  | .isFalse _ => none

def inspect (sep : Separates s p) (tight : count r d 0 j=k+1)
    (b : Fin k → Bool) : Option (Label r d j) :=
  validate s p b (propose s p sep tight b)

include sep tight in
theorem inspect_iff (a : Label r d j) (b : Fin k → Bool) :
    inspect s p sep tight b=some a ↔ ValidBits s p a b := by
  unfold inspect validate
  split
  · next h _ =>
    constructor
    · intro e
      rw [←Option.some.inj e]
      exact h
    exact fun u=>congrArg some (from_valid s p sep tight a b u)
  · next h _ =>
    refine ⟨fun e=>(nomatch e),fun u=>False.elim (h ?_)⟩
    rw [from_valid s p sep tight a b u]
    exact u

include sep tight in
theorem roundtrip (a : Label r d j) : inspect s p sep tight (bits s p a)=some a :=
  (inspect_iff s p sep tight a _).mpr (fun _=>rfl)

include sep tight in
theorem rejects (b : Fin k → Bool) :
    inspect s p sep tight b=none ↔ ¬∃ a, ValidBits s p a b := by
  constructor
  · rintro h ⟨a,g⟩
    have e := (inspect_iff s p sep tight a b).mpr g
    rw [h] at e
    nomatch e
  intro h
  cases e : inspect s p sep tight b with
  | none => rfl
  | some a => exact False.elim (h ⟨a,(inspect_iff s p sep tight a b).mp e⟩)

include sep tight in
theorem zero_row :
    inspect s p sep tight (fun _=>false) = some (owner s p sep tight none) := by
  apply (inspect_iff ..).mpr
  have u := (best_iff s p sep tight _ none).mpr rfl
  intro v
  cases h : bits s p (owner s p sep tight none) v with
  | false => rfl
  | true => exact False.elim (u v v.isLt ((positive ..).mp h))

#print axioms positive
#print axioms best_bit
#print axioms propose
#print axioms from_valid
#print axioms inspect
#print axioms inspect_iff
#print axioms roundtrip
#print axioms rejects
#print axioms zero_row

-- Once 'last' is known, no scan of label signatures is needed to
-- invert the constructive panel. This does not assert a runtime bound.
theorem size (s : Ready r d j) : count r d 0 j = count r d 0 j - 1 + 1 := by
  have b := (SuffixSharp.machine s).accept.isLt
  cases e : count r d 0 j with
  | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le b (Nat.le_of_eq e)))
  | succ n => rfl

def direct (o : Option (Fin (count r d 0 j - 1))) : Label r d j :=
  match o with
  | none => last s
  | some u => skip (last s) u

theorem direct_ok (o : Option (Fin (count r d 0 j - 1))) :
    owner s (panel s) (separates s) (size s) o = direct s o := by
  apply (best_iff ..).mp
  cases o with
  | none =>
    intro v _ h
    exact omitted (last s) v (decides s _ _ (longest s _) h)
  | some u =>
    exact ⟨(first_hit s (skip (last s) u)).1,
      fun v _ h=>(first_hit s (skip (last s) u)).2 _ h⟩

def directRead (b : Fin (count r d 0 j - 1) → Bool) : Label r d j :=
  direct s (shortestBit (panel s) b)

theorem direct_inverse (a : Label r d j) :
    directRead s (bits s (panel s) a)=a :=
  (direct_ok s _).symm.trans (from_valid s _ (separates s) (size s) a _ (fun _=>rfl))

def verify (b : Fin (count r d 0 j - 1) → Bool) : Option (Label r d j) :=
  validate s (panel s) b (directRead s b)

theorem verify_eq (b : Fin (count r d 0 j - 1) → Bool) :
    verify s b=inspect s (panel s) (separates s) (size s) b := by
  unfold inspect propose
  rw [direct_ok]
  rfl

theorem exact_response (a : Label r d j) (b : Fin (count r d 0 j - 1) → Bool) :
    verify s b=some a ↔ ∀ v, bits s (panel s) a v=b v := by
  rw [verify_eq]
  exact inspect_iff ..

#print axioms size
#print axioms direct_ok
#print axioms direct_inverse
#print axioms verify_eq
#print axioms exact_response

-- Binary three: all-negative and an impossible signature. The
-- unchecked proposer always gives a label. It does NOT correct noise.
def demo (r d : Body) :=
  let h := compiled r d
  (verify h (fun _=>false), directRead h (fun _=>true), verify h (fun _=>true))
#eval demo (PrimeOrbit.body 0) (PrimeOrbit.body 2)
#eval demo (PrimeOrbit.body 8) .x
end FreeProofAction.SuffixPanel
