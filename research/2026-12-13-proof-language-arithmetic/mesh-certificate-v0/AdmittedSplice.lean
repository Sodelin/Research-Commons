import Init
set_option autoImplicit false

/- Nolan Downard's proof-language project. Constructive relational readout.
   All statements concern exactly the supplied family of tests. No totality,
   unique matching, finite domain, decidability or representative is assumed.
   Propositional witnesses are not extracted as data. -/
namespace AdmittedSplice
universe u v w t
variable {I : Type u} {Y : Type v} {X : Type w} {M : Type t}
variable (read : I → Y → Prop)

-- Record availability separately: without any tests, empty still differs
-- from nonempty. "Must" alone is vacuous on an empty output relation.
def Live (P : Y → Prop) : Prop := ∃ y, P y
def May (P : Y → Prop) (i : I) : Prop := ∃ y, P y ∧ read i y
def Must (P : Y → Prop) (i : I) : Prop := ∀ y, P y → read i y

-- A directed comparison: P adds no new hits and spoils no guarantees of Q.
structure Below (P Q : Y → Prop) : Prop where
  live : Live P → Live Q
  may : ∀ i, May read P i → May read Q i
  must : ∀ i, Must read Q i → Must read P i

def Same (P Q : Y → Prop) : Prop := Below read P Q ∧ Below read Q P

theorem mono {P Q : Y → Prop} (h : ∀ y, P y → Q y) : Below read P Q :=
  ⟨fun ⟨y,p⟩ => ⟨y,h y p⟩,
   fun _ ⟨y,p,r⟩ => ⟨y,h y p,r⟩,
   fun _ k y p => k y (h y p)⟩

theorem chain {P Q S : Y → Prop} (p : Below read P Q) (q : Below read Q S) :
    Below read P S :=
  ⟨fun h => q.live (p.live h), fun i h => q.may i (p.may i h),
   fun i h => p.must i (q.must i h)⟩

-- Largest set of individually harmless outputs for P. Witnesses for
-- different test hits need not coincide; a joint test must be supplied.
def Hull (P : Y → Prop) (y : Y) : Prop :=
  Live P ∧ (∀ i, read i y → May read P i) ∧ (∀ i, Must read P i → read i y)

theorem below_iff {P Q : Y → Prop} :
    Below read P Q ↔ ∀ y, P y → Hull read Q y := by
  constructor
  · exact fun h y p => ⟨h.live ⟨y,p⟩, fun i r => h.may i ⟨y,p,r⟩,
                         fun i k => h.must i k y p⟩
  · exact fun h => ⟨fun ⟨y,p⟩ => (h y p).1, fun i ⟨y,p,r⟩ => (h y p).2.1 i r,
                     fun i k y p => (h y p).2.2 i k⟩

theorem hull_exact (P : Y → Prop) : Same read (Hull read P) P :=
  ⟨(below_iff read).mpr (fun _ h => h),
   mono read ((below_iff read).mp (mono read (fun _ h => h)))⟩

variable (enter : X → M → Prop) (offer : M → Y → Prop)

-- Both edge predicates include their actual admission conditions.
def direct (x : X) (y : Y) : Prop := ∃ m, enter x m ∧ offer m y
def pooled (E : M → M → Prop) (x : X) (y : Y) : Prop :=
  ∃ m n, enter x m ∧ E m n ∧ offer n y

-- Check a candidate pair against the ORIGINAL readouts. No mention of E.
def Safe (m n : M) : Prop :=
  ∀ x, enter x m → ∀ y, offer n y → Hull read (direct enter offer x) y

theorem largest (E : M → M → Prop) :
    (∀ x, Below read (pooled enter offer E x) (direct enter offer x)) ↔
    (∀ m n, E m n → Safe read enter offer m n) := by
  constructor
  · exact fun h m n e x a y b => (below_iff read).mp (h x) y ⟨m,n,a,e,b⟩
  · intro h x
    apply (below_iff read).mpr
    exact fun y ⟨m,n,a,e,b⟩ => h m n e x a y b

-- Reflexivity suffices for retention; actual retention of old observations
-- can also be used directly as the other half of Same for a partial E.
theorem preserve_iff (E : M → M → Prop) (refl : ∀ m, E m m) :
    (∀ x, Same read (pooled enter offer E x) (direct enter offer x)) ↔
    (∀ m n, E m n → Safe read enter offer m n) :=
  ⟨fun h => (largest read enter offer E).mp (fun x => (h x).1),
   fun h x => ⟨(largest read enter offer E).mpr h x,
     mono read (fun _ ⟨m,a,b⟩ => ⟨m,m,a,refl m,b⟩)⟩⟩

theorem maximal_works :
    ∀ x, Same read (pooled enter offer (Safe read enter offer) x) (direct enter offer x) :=
  (preserve_iff read enter offer _ (fun m _ a =>
    (below_iff read).mp (mono read (fun _ b => ⟨m,a,b⟩)))).mpr (fun _ _ h => h)

-- Context-independent sufficient condition. The direction is intentional:
-- anything offered at n must be harmless for m, not conversely.
theorem local_safe {m n : M} (h : Below read (offer n) (offer m)) :
    Safe read enter offer m n :=
  fun _ a => (below_iff read).mp (chain read h
    (mono read (fun _ b => ⟨m,a,b⟩)))

-- Isolation need only be observational, not literal uniqueness of entry.
def Isolates : Prop :=
  ∀ m, ∃ x, enter x m ∧ Below read (direct enter offer x) (offer m)

theorem local_iff (iso : Isolates read enter offer) (m n : M) :
    Safe read enter offer m n ↔ Below read (offer n) (offer m) := by
  refine ⟨?_,local_safe read enter offer⟩
  intro h
  obtain ⟨x,a,k⟩ := iso m
  exact chain read ((below_iff read).mpr (h x a)) k

-- For actual grouping, the coarsest possible identification under isolation
-- is precisely agreement of the offered profiles.
theorem grouping_iff (iso : Isolates read enter offer)
    (E : M → M → Prop) (eqv : Equivalence E) :
    (∀ x, Same read (pooled enter offer E x) (direct enter offer x)) ↔
    (∀ m n, E m n → Same read (offer m) (offer n)) := by
  constructor
  · intro h m n e
    have k := (preserve_iff read enter offer E eqv.refl).mp h
    exact ⟨(local_iff read enter offer iso n m).mp (k n m (eqv.symm e)),
           (local_iff read enter offer iso m n).mp (k m n e)⟩
  · exact fun h => (preserve_iff read enter offer E eqv.refl).mpr
      (fun m n e => local_safe read enter offer (h m n e).2)

theorem profile_equiv :
    Equivalence (fun m n => Same read (offer m) (offer n)) :=
  ⟨fun _ => ⟨mono read (fun _ h => h),mono read (fun _ h => h)⟩,
   fun h => ⟨h.2,h.1⟩,
   fun h k => ⟨chain read h.1 k.1,chain read k.2 h.2⟩⟩

-- An admission gate may NOT be detached from the originating state.
-- Reject denied rows before forgetting their name, or the rejected output
-- can piggyback on the admission of another row.
namespace Gate
inductive Tag | kept | denied
open Tag
def pass : Tag → Prop
  | kept => True
  | denied => False

def native (y : Tag) : Prop := ∃ m, pass m ∧ m = y
def early (y : Tag) : Prop := (∃ m, pass m) ∧ (∃ n : Tag, n = y)
def test (_ : Unit) := pass

theorem gate_failure :
    Must test native () ∧ ¬ Must test early () :=
  ⟨fun _ ⟨_,p,e⟩ => e ▸ p, fun h => h denied ⟨⟨kept,True.intro⟩,denied,rfl⟩⟩

theorem gate_is_pool (y : Tag) :
    pooled (fun _ : Unit => pass) (fun n y : Tag => n = y)
      (fun _ _ => True) () y ↔ early y :=
  ⟨fun ⟨m,n,p,_,e⟩ => ⟨⟨m,p⟩,n,e⟩,
   fun ⟨⟨m,p⟩,n,e⟩ => ⟨m,n,p,True.intro,e⟩⟩
end Gate
-- Fixed-context safety need not admit a largest safe EQUIVALENCE.
-- Every state is reachable and productive. The middle state is entered
-- only in a context that already sees both outer states.
namespace Masking
inductive Tag | left | mid | right
open Tag
def inlet (x m : Tag) := x = m ∨ x = mid
def emit (m y : Tag) := y = m ∨ y = mid
def hit (_ : Unit) (y : Tag) := y = right
def ok := Safe hit inlet emit

theorem into_mid (m : Tag) : ok m mid :=
  local_safe hit inlet emit (mono hit (fun _ h => Or.inr (h.elim id id)))

theorem out_of_mid (m : Tag) : ok mid m := by
  intro x a
  have i : inlet x m := Or.inr (a.elim id id)
  exact (below_iff hit).mp (mono hit (fun _ b => ⟨m,i,b⟩))

theorem no_cross : ¬ ok left right := by
  intro h
  obtain ⟨y,⟨m,a,b⟩,r⟩ := (h left (.inl rfl) right (.inl rfl)).2.1 () rfl
  have e : left = m := a.elim id (fun q => nomatch q)
  have f : y = left := b.elim (fun q => q.trans e.symm)
    (fun q => False.elim (Tag.noConfusion (q.symm.trans r)))
  exact Tag.noConfusion (f.symm.trans r)

def merge (t m n : Tag) :=
  m = n ∨ ((m = t ∨ m = mid) ∧ (n = t ∨ n = mid))

theorem merge_equiv (t : Tag) : Equivalence (merge t) := by
  constructor
  · exact fun _ => .inl rfl
  · exact fun h => h.elim (fun e => .inl e.symm) (fun p => .inr ⟨p.2,p.1⟩)
  · intro a b c h k
    rcases h with rfl | p
    · exact k
    rcases k with rfl | q
    · exact .inr p
    exact .inr ⟨p.1,q.2⟩

theorem merge_ok (t m n : Tag) (e : merge t m n) : ok m n := by
  have self : ∀ a, ok a a :=
    fun _ => local_safe hit inlet emit (mono hit (fun _ h => h))
  rcases e with rfl | ⟨p,q⟩
  · exact self _
  rcases q with rfl | rfl
  · rcases p with rfl | rfl
    · exact self _
    · exact out_of_mid _
  · exact into_mid _

theorem no_greatest :
    ¬ ∃ E : Tag → Tag → Prop, Equivalence E ∧ (∀ m n, E m n → ok m n) ∧
      ∀ F : Tag → Tag → Prop, Equivalence F → (∀ m n, F m n → ok m n) →
        ∀ m n, F m n → E m n := by
  rintro ⟨E,eqv,safe,big⟩
  have l := big (merge left) (merge_equiv left) (merge_ok left)
    left mid (.inr ⟨.inl rfl,.inr rfl⟩)
  have r := big (merge right) (merge_equiv right) (merge_ok right)
    mid right (.inr ⟨.inr rfl,.inl rfl⟩)
  exact no_cross (safe _ _ (eqv.trans l r))
end Masking

#print axioms Masking.into_mid
#print axioms Masking.out_of_mid
#print axioms Masking.no_cross
#print axioms Masking.merge_equiv
#print axioms Masking.merge_ok
#print axioms Masking.no_greatest

#print axioms mono
#print axioms chain
#print axioms below_iff
#print axioms hull_exact
#print axioms largest
#print axioms preserve_iff
#print axioms maximal_works
#print axioms local_safe
#print axioms local_iff
#print axioms grouping_iff
#print axioms profile_equiv
#print axioms Gate.gate_failure
#print axioms Gate.gate_is_pool
end AdmittedSplice
