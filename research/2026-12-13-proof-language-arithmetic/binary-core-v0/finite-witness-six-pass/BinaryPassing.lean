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


namespace FreeProofAction.BinaryPassing
open FreeProofAction RelationalPassing ChurchPassing

abbrev Batch (p s : Body) := Σ out : Body, Pass p s out

-- This macro deliberately reuses a producer, not the terminal value.
def twice {p s : Body} (first : Batch p s) : Batch (splice p p) s :=
  let second := rebase first.1 first.2
  ⟨second.1,fuse first.2 second.2⟩

theorem twice_seam {p s : Body} (first : Batch p s) :
    FreeProofAction.RelationalPassing.cut p p (twice first).2 = ⟨first.1,first.2,(rebase first.1 first.2).2⟩ :=
  cut_fuse first.2 (rebase first.1 first.2).2

def appendOne {p s : Body} (r : Batch p s) : Batch (.app p) s :=
  ⟨.app r.1,.next r.2⟩

inductive Plan where
  | empty
  | bit (prior : Plan) (value : Bool)

def unary : Plan → Body
  | .empty => .x
  | .bit w false => splice (unary w) (unary w)
  | .bit w true => .app (splice (unary w) (unary w))

def pack (s : Body) : (w : Plan) → Batch (unary w) s
  | .empty => ⟨s,.stop s⟩
  | .bit w false => twice (pack s w)
  | .bit w true => appendOne (twice (pack s w))

theorem any_batch_exact {p s : Body} (w : Batch p s) :
    w = ⟨execute p s,execution p s⟩ := by
  obtain ⟨o,h⟩ := w
  have e := reads h
  cases e
  exact congrArg (fun h => (⟨execute p s,h⟩ : Batch p s)) (pass_trace_unique _ _)

theorem binary_exact (s : Body) (w : Plan) :
    pack s w = ⟨execute (unary w) s,execution (unary w) s⟩ :=
  any_batch_exact _

def hops {p s o : Body} : Pass p s o → Nat
  | .stop _ => 0
  | .next h => hops h+1

theorem rebase_hops {p s o : Body} (t : Body) (h : Pass p s o) :
    hops (rebase t h).2=hops h := by
  induction h with
  | stop s => rfl
  | next h ih =>
    change hops (rebase t h).2+1=hops h+1
    rw [ih]

theorem fuse_hops {p q s m o : Body} (h : Pass q s m) (k : Pass p m o) :
    hops (fuse h k)=hops h+hops k := by
  induction k with
  | stop _ => rfl
  | next k ih =>
    change hops (fuse h k)+1=hops h+(hops k+1)
    rw [ih,Nat.add_assoc]

theorem twice_hops {p s : Body} (r : Batch p s) :
    hops (twice r).2=hops r.2+hops r.2 :=
  (fuse_hops r.2 _).trans (congrArg (hops r.2+·) (rebase_hops r.1 r.2))

def weight : Plan → Nat
  | .empty => 0
  | .bit w false => weight w+weight w
  | .bit w true => weight w+weight w+1

theorem packed_hops (s : Body) (w : Plan) : hops (pack s w).2=weight w := by
  induction w with
  | empty => rfl
  | bit w b ih =>
    cases b
    · change hops (twice (pack s w)).2=weight w+weight w
      rw [twice_hops,ih]
    · change hops (twice (pack s w)).2+1=weight w+weight w+1
      rw [twice_hops,ih]

def depth : Plan → Nat
  | .empty => 0
  | .bit w _ => depth w+1

def allOnes : Nat → Plan
  | 0 => .empty
  | n+1 => .bit (allOnes n) true

theorem all_ones_depth (n : Nat) : depth (allOnes n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem all_ones_expansion (s : Body) (n : Nat) :
    hops (pack s (allOnes n)).2+1=2^n := by
  rw [packed_hops]
  induction n with
  | zero => rfl
  | succ n ih =>
    change weight (allOnes n)+weight (allOnes n)+1+1=2^(n+1)
    rw [Nat.pow_succ,Nat.mul_two,←ih]
    let v := weight (allOnes n)
    calc
      v+v+1+1 = v+(v+1)+1 := congrArg (·+1) (Nat.add_assoc v v 1)
      _ = (v+1)+v+1 := congrArg (·+1) (Nat.add_comm v (v+1))
      _ = (v+1)+(v+1) := Nat.add_assoc (v+1) v 1

#print axioms twice
#print axioms twice_seam
#print axioms binary_exact
#print axioms rebase_hops
#print axioms twice_hops
#print axioms packed_hops
#print axioms all_ones_depth
#print axioms all_ones_expansion
end FreeProofAction.BinaryPassing
