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
