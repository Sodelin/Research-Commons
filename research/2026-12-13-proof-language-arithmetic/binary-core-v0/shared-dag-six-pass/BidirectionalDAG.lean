import BinaryFamily.Body

namespace FreeProofAction.RelationalPassing
open FreeProofAction

inductive Pass : Body → Body → Body → Type where
  | stop (seed : Body) : Pass .x seed seed
  | next {phrase seed out : Body} : Pass phrase seed out → Pass (.app phrase) seed (.app out)

def execute (phrase seed : Body) : Body := splice phrase seed

def execution : (p s : Body) → Pass p s (execute p s)
  | .x,s => .stop s
  | .app p,s => .next (execution p s)

theorem reads {p s o : Body} (h : Pass p s o) : execute p s=o := by
  induction h with
  | stop s => rfl
  | next h ih => exact congrArg Body.app ih

theorem graph_exact (p s o : Body) : Nonempty (Pass p s o) ↔ execute p s=o := by
  constructor
  · rintro ⟨h⟩
    exact reads h
  · intro h
    cases h
    exact ⟨execution p s⟩

theorem pass_trace_unique {p s o : Body} (h k : Pass p s o) : h=k := by
  induction h with
  | stop s => cases k; rfl
  | next t ih =>
    cases k with
    | next u => exact congrArg Pass.next (ih u)

def Joined (p q s o : Body) : Type :=
  Σ m : Body, Pass q s m × Pass p m o

def fuse {p q s m o : Body} (h : Pass q s m) : Pass p m o → Pass (splice p q) s o
  | .stop _ => h
  | .next t => .next (fuse h t)

def cut : (p q : Body) → {s o : Body} → Pass (splice p q) s o → Joined p q s o
  | .x,_,_,o,h => ⟨o,h,.stop o⟩
  | .app p,q,_,_,.next h =>
    let j := cut p q h
    ⟨j.1,j.2.1,.next j.2.2⟩

def joinPass {p q s o : Body} (j : Joined p q s o) : Pass (splice p q) s o :=
  fuse j.2.1 j.2.2

theorem cut_fuse {p q s m o : Body} (h : Pass q s m) (k : Pass p m o) :
    cut p q (fuse h k) = (⟨m,h,k⟩ : Joined p q s o) := by
  induction k with
  | stop => rfl
  | next t ih =>
    simp only [fuse,cut]
    rw [ih]

theorem fuse_cut {p q s o : Body} (h : Pass (splice p q) s o) :
    joinPass (cut p q h)=h := pass_trace_unique _ _

theorem join_cut {p q s o : Body} (j : Joined p q s o) :
    cut p q (joinPass j)=j := by
  obtain ⟨m,h,k⟩ := j
  exact cut_fuse h k

theorem cut_middle_exact {p q s o : Body} (h : Pass (splice p q) s o) :
    (cut p q h).1=execute q s :=
  (reads (cut p q h).2.1).symm

theorem execution_iff_join (p q s o : Body) :
    execute (splice p q) s=o ↔ ∃ m, Nonempty (Pass q s m) ∧ Nonempty (Pass p m o) := by
  constructor
  · intro h
    obtain ⟨h'⟩ := (graph_exact (splice p q) s o).mpr h
    let j := cut p q h'
    exact ⟨j.1,⟨j.2.1⟩,⟨j.2.2⟩⟩
  · rintro ⟨m,⟨h⟩,⟨k⟩⟩
    exact reads (fuse h k)

-- Matching a shared leading passage on opposite witnesses does not
-- require a numerical counter or a primitive equality in the object syntax.
def CrossPass (p n a b : Body) := Σ t : Body, Pass p b t × Pass a n t

def addShared {p n a b : Body} (r : CrossPass p n a b) : CrossPass (.app p) n (.app a) b :=
  ⟨.app r.1,.next r.2.1,.next r.2.2⟩

def cancelShared {p n a b : Body} : CrossPass (.app p) n (.app a) b → CrossPass p n a b
  | ⟨.app t,.next l,.next r⟩ => ⟨t,l,r⟩

theorem cancel_addShared {p n a b : Body} (r : CrossPass p n a b) :
    cancelShared (addShared r)=r := by cases r; rfl

theorem add_cancelShared {p n a b : Body} (r : CrossPass (.app p) n (.app a) b) :
    addShared (cancelShared r)=r := by
  obtain ⟨t,l,r⟩ := r
  cases l with
  | next l => cases r; rfl

theorem cross_exact (p n a b : Body) :
    Nonempty (CrossPass p n a b) ↔ splice p b=splice a n := by
  constructor
  · rintro ⟨t,l,r⟩
    exact (reads l).trans (reads r).symm
  · intro h
    exact ⟨⟨splice p b,execution p b,h.symm ▸ execution a n⟩⟩


def frameSeed {p s t : Body} : Pass p s t → Pass p (.app s) (.app t)
  | .stop _ => .stop _
  | .next h => .next (frameSeed h)

private theorem framed_cannot_stop_at_empty {p s : Body} (h : Pass p (.app s) .x) : False := by
  cases h

def unframeSeed : (p : Body) → {s t : Body} → Pass p (.app s) (.app t) → Pass p s t
  | .x,_,_,.stop _ => .stop _
  | .app _,_,.x,.next h => False.elim (framed_cannot_stop_at_empty h)
  | .app p,_,.app _,.next h => .next (unframeSeed p h)

def addNeutral {p n a b : Body} (r : CrossPass p n a b) :
    CrossPass (.app p) (.app n) a b :=
  ⟨.app r.1,.next r.2.1,frameSeed r.2.2⟩

def cancelNeutral {p n a b : Body} :
    CrossPass (.app p) (.app n) a b → CrossPass p n a b
  | ⟨.app t,.next l,r⟩ => ⟨t,l,unframeSeed a r⟩

theorem cancel_addNeutral {p n a b : Body} (r : CrossPass p n a b) :
    cancelNeutral (addNeutral r)=r := by
  obtain ⟨t,l,r⟩ := r
  change (⟨t,l,unframeSeed a (frameSeed r)⟩ : CrossPass p n a b)=⟨t,l,r⟩
  rw [pass_trace_unique (unframeSeed a (frameSeed r)) r]

theorem add_cancelNeutral {p n a b : Body} (r : CrossPass (.app p) (.app n) a b) :
    addNeutral (cancelNeutral r)=r := by
  obtain ⟨t,l,r⟩ := r
  cases l with
  | next l =>
    change (⟨.app _,.next l,frameSeed (unframeSeed a r)⟩ :
      CrossPass (.app p) (.app n) a b)=⟨.app _,.next l,r⟩
    rw [pass_trace_unique (frameSeed (unframeSeed a r)) r]

#print axioms cancel_addNeutral
#print axioms add_cancelNeutral
#print axioms reads
#print axioms graph_exact
#print axioms pass_trace_unique
#print axioms cut_fuse
#print axioms fuse_cut
#print axioms join_cut
#print axioms cut_middle_exact
#print axioms execution_iff_join
#print axioms cancel_addShared
#print axioms add_cancelShared
#print axioms cross_exact
end FreeProofAction.RelationalPassing


namespace FreeProofAction.ChurchPassing
open FreeProofAction RelationalPassing

abbrev Phrase := (A : Type) → A → (A→A) → A

def zeroPhrase : Phrase := fun _ z _ => z
def nextPhrase (w : Phrase) : Phrase := fun A z f => f (w A z f)

structure Packet (seed : Body) where
  phrase : Body
  out : Body
  trace : Pass phrase seed out

def initial (s : Body) : Packet s := ⟨.x,s,.stop s⟩
def extend {s : Body} (p : Packet s) : Packet s :=
  ⟨.app p.phrase,.app p.out,.next p.trace⟩

-- A successful run produces trace evidence while it produces values.
def emit (w : Phrase) (s : Body) : Packet s := w (Packet s) (initial s) extend
def readback (w : Phrase) : Body := w Body .x .app

def Natural (w : Phrase) : Prop :=
  ∀ (A B : Type) (z : A) (f : A→A) (g : B→B) (map : A→B),
    (∀ t, map (f t)=g (map t)) → map (w A z f)=w B (map z) g

inductive Generated : Phrase → Type 1 where
  | initial : Generated zeroPhrase
  | extend {w : Phrase} : Generated w → Generated (nextPhrase w)

theorem generated_natural {w : Phrase} (tr : Generated w) : Natural w := by
  induction tr with
  | initial => intro _ _ _ _ _ _ _; rfl
  | @extend w tr ih =>
    intro A B z f g map h
    change map (f (w A z f))=g (w B (map z) g)
    exact (h _).trans (congrArg g (ih A B z f g map h))

theorem emit_readback {w : Phrase} (nw : Natural w) (s : Body) :
    (emit w s).phrase=readback w :=
  nw (Packet s) Body (initial s) extend Body.app Packet.phrase (fun _ => rfl)

def witness (w : Phrase) (s : Body) (compat : (emit w s).phrase=readback w) :
    Σ out : Body, Pass (readback w) s out :=
  ⟨(emit w s).out,compat ▸ (emit w s).trace⟩

def rebase {p s o : Body} (t : Body) :
    Pass p s o → Σ out : Body, Pass p t out
  | .stop _ => ⟨t,.stop t⟩
  | .next h =>
    let r := rebase t h
    ⟨.app r.1,.next r.2⟩

-- The held packet names the plan actually produced. It need not be
-- compared to an independent readback in order to reuse that plan.
def reuse {s : Body} (held : Packet s) (t : Body) :
    Σ out : Body, Pass held.phrase t out :=
  rebase t held.trace

theorem reuse_matches_execution {s : Body} (held : Packet s) (t : Body) :
    (reuse held t).1=execute held.phrase t :=
  (reads (reuse held t).2).symm

theorem independent_emit_matches_reuse {w : Phrase} (nw : Natural w) (s t : Body) :
    (reuse (emit w s) t).1=(emit w t).out := by
  rw [reuse_matches_execution,emit_readback nw s,←emit_readback nw t]
  exact reads (emit w t).trace

#print axioms emit
#print axioms generated_natural
#print axioms emit_readback
#print axioms witness
#print axioms rebase
#print axioms reuse_matches_execution
#print axioms independent_emit_matches_reuse
end FreeProofAction.ChurchPassing


namespace FreeProofAction.BidirectionalPassDAG
open FreeProofAction RelationalPassing ChurchPassing

abbrev Directed := (A : Type) → (A→A) → (A→A) → A→A

structure Entry where
  forward : Directed
  reverse : Directed

def idle : Entry := ⟨fun _ _ _ x => x,fun _ _ _ x => x⟩
def step : Entry := ⟨fun _ f _ x => f x,fun _ _ g x => g x⟩
def invert (p : Entry) : Entry := ⟨p.reverse,p.forward⟩
def join (p q : Entry) : Entry :=
  ⟨fun A f g x => p.forward A f g (q.forward A f g x),
    fun A f g x => q.reverse A f g (p.reverse A f g x)⟩

def Reversible (p : Entry) : Prop :=
  ∀ (A : Type) (f g : A→A),
    (∀ x, g (f x)=x) → (∀ x, f (g x)=x) →
    (∀ x, p.reverse A f g (p.forward A f g x)=x) ∧
    (∀ x, p.forward A f g (p.reverse A f g x)=x)

theorem idle_reversible : Reversible idle := fun _ _ _ _ _ => ⟨fun _ => rfl,fun _ => rfl⟩
theorem step_reversible : Reversible step := fun _ _ _ l r => ⟨l,r⟩

theorem invert_preserves {p : Entry} (h : Reversible p) : Reversible (invert p) := by
  intro A f g hf hg
  exact ⟨(h A f g hf hg).2,(h A f g hf hg).1⟩

theorem join_preserves {p q : Entry} (h : Reversible p) (k : Reversible q) :
    Reversible (join p q) := by
  intro A f g hf hg
  have hp := h A f g hf hg
  have hq := k A f g hf hg
  constructor
  · intro x
    change q.reverse A f g (p.reverse A f g (p.forward A f g (q.forward A f g x)))=x
    rw [hp.1,hq.1]
  · intro x
    change p.forward A f g (q.forward A f g (q.reverse A f g (p.reverse A f g x)))=x
    rw [hq.2,hp.2]

inductive Table (A : Type u) : Nat → Type u where
  | empty : Table A 0
  | push {n : Nat} : A → Table A n → Table A (n+1)

inductive Ref : Nat → Type where
  | newest {n : Nat} : Ref (n+1)
  | earlier {n : Nat} : Ref n → Ref (n+1)

def lookup {A : Type u} : {n : Nat} → Table A n → Ref n → A
  | _,.empty,i => nomatch i
  | _,.push a as,i =>
    match i with
    | .newest => a
    | .earlier j => lookup as j

inductive Op (n : Nat) where
  | idle
  | step
  | invert (i : Ref n)
  | join (i j : Ref n)

def interpret {n : Nat} (xs : Table Entry n) : Op n → Entry
  | .idle => idle
  | .step => step
  | .invert i => invert (lookup xs i)
  | .join i j => join (lookup xs i) (lookup xs j)

inductive Program : Nat → Type where
  | empty : Program 0
  | write {n : Nat} : Program n → Op n → Program (n+1)

def compile : {n : Nat} → Program n → Table Entry n
  | _,.empty => .empty
  | _,.write p op =>
    let cached := compile p
    let entry := interpret cached op
    .push entry cached

-- Previous semantic entries are reused, never recomputed by a reference.
theorem lookup_old {n : Nat} (p : Program n) (op : Op n) (i : Ref n) :
    lookup (compile (.write p op)) (.earlier i)=lookup (compile p) i := rfl

theorem lookup_new {n : Nat} (p : Program n) (op : Op n) :
    lookup (compile (.write p op)) .newest=interpret (compile p) op := rfl

theorem interpret_reversible {n : Nat} (xs : Table Entry n)
    (h : ∀ i, Reversible (lookup xs i)) (op : Op n) : Reversible (interpret xs op) := by
  cases op with
  | idle => exact idle_reversible
  | step => exact step_reversible
  | invert i => exact invert_preserves (h i)
  | join i j => exact join_preserves (h i) (h j)

theorem compiled_reversible {n : Nat} (p : Program n) (i : Ref n) :
    Reversible (lookup (compile p) i) := by
  induction p with
  | empty => cases i
  | write p op ih =>
    cases i with
    | newest => exact interpret_reversible (compile p) ih op
    | earlier j => exact ih j

def forwardWord (p : Entry) : Phrase := fun A x f => p.forward A f f x
def reverseWord (p : Entry) : Phrase := fun A x f => p.reverse A f f x
def Good (p : Entry) : Prop := Natural (forwardWord p) ∧ Natural (reverseWord p)

private theorem natural_compose {p q : Phrase} (hp : Natural p) (hq : Natural q) :
    Natural (fun A x f => p A (q A x f) f) := by
  intro A B z f g map h
  change map (p A (q A z f) f)=p B (q B (map z) g) g
  exact (hp A B (q A z f) f g map h).trans
    (congrArg (fun x => p B x g) (hq A B z f g map h))

theorem interpreted_natural {n : Nat} (xs : Table Entry n)
    (h : ∀ i, Good (lookup xs i)) (op : Op n) : Good (interpret xs op) := by
  cases op with
  | idle =>
    exact ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
  | step =>
    exact ⟨fun _ _ x _ _ _ h => h x,fun _ _ x _ _ _ h => h x⟩
  | invert i => exact ⟨(h i).2,(h i).1⟩
  | join i j =>
    exact ⟨natural_compose (p:=forwardWord (lookup xs i)) (q:=forwardWord (lookup xs j))
      (h i).1 (h j).1,natural_compose (p:=reverseWord (lookup xs j)) (q:=reverseWord (lookup xs i))
      (h j).2 (h i).2⟩

theorem compiled_natural {n : Nat} (p : Program n) (i : Ref n) :
    Good (lookup (compile p) i) := by
  induction p with
  | empty => cases i
  | write p op ih =>
    cases i with
    | newest => exact interpreted_natural (compile p) ih op
    | earlier j => exact ih j

def bodyEvidence {n : Nat} (p : Program n) (i : Ref n) (seed : Body) :
    (Σ out, Pass (readback (forwardWord (lookup (compile p) i))) seed out) ×
      (Σ out, Pass (readback (reverseWord (lookup (compile p) i))) seed out) :=
  let actions := lookup (compile p) i
  let good := compiled_natural p i
  ⟨witness (forwardWord actions) seed (emit_readback good.1 seed),
    witness (reverseWord actions) seed (emit_readback good.2 seed)⟩


def stage {A : Type} {n : Nat} (f g : A→A) (xs : Table ((A→A)×(A→A)) n) :
    Op n → (A→A)×(A→A)
  | .idle => ⟨fun x => x,fun x => x⟩
  | .step => ⟨f,g⟩
  | .invert i => let a := lookup xs i; ⟨a.2,a.1⟩
  | .join i j =>
    let a := lookup xs i
    let b := lookup xs j
    ⟨fun x => a.1 (b.1 x),fun x => b.2 (a.2 x)⟩

-- Like compile, but specialize the carrier and primitive actions before
-- composing the cached rows; no underlying expanded Body is built here.
def specialize {A : Type} (f g : A→A) : {n : Nat} → Program n →
    Table ((A→A)×(A→A)) n
  | _,.empty => .empty
  | _,.write p op =>
    let xs := specialize f g p
    let value := stage f g xs op
    .push value xs

theorem stage_exact {A : Type} {n : Nat} (f g : A→A)
    (concrete : Table ((A→A)×(A→A)) n) (semantic : Table Entry n)
    (h : ∀ i x, (lookup concrete i).1 x=(lookup semantic i).forward A f g x ∧
      (lookup concrete i).2 x=(lookup semantic i).reverse A f g x)
    (op : Op n) (x : A) :
    (stage f g concrete op).1 x=(interpret semantic op).forward A f g x ∧
      (stage f g concrete op).2 x=(interpret semantic op).reverse A f g x := by
  cases op with
  | idle => exact ⟨rfl,rfl⟩
  | step => exact ⟨rfl,rfl⟩
  | invert i => exact ⟨(h i x).2,(h i x).1⟩
  | join i j =>
    change (lookup concrete i).1 ((lookup concrete j).1 x)=
      (lookup semantic i).forward A f g ((lookup semantic j).forward A f g x) ∧
      (lookup concrete j).2 ((lookup concrete i).2 x)=
      (lookup semantic j).reverse A f g ((lookup semantic i).reverse A f g x)
    rw [(h j x).1,(h i x).2]
    exact ⟨(h i _).1,(h j _).2⟩

theorem specialization_exact {A : Type} {n : Nat} (f g : A→A)
    (p : Program n) (i : Ref n) (x : A) :
    (lookup (specialize f g p) i).1 x=(lookup (compile p) i).forward A f g x ∧
      (lookup (specialize f g p) i).2 x=(lookup (compile p) i).reverse A f g x := by
  induction p generalizing x with
  | empty => cases i
  | write p op ih =>
    cases i with
    | newest => exact stage_exact f g (specialize f g p) (compile p) ih op x
    | earlier j => exact ih j x

#print axioms specialization_exact
theorem positive_body_no_global_reverse (r : Body→Body) :
    ¬(∀ t, Body.app (r t)=t) := by
  intro h
  have bad := h Body.x
  cases bad

#print axioms lookup_old
#print axioms lookup_new
#print axioms join_preserves
#print axioms compiled_reversible
#print axioms compiled_natural
#print axioms bodyEvidence
#print axioms positive_body_no_global_reverse
end FreeProofAction.BidirectionalPassDAG
