import Init
import Init.Omega
set_option autoImplicit false

namespace ConservationCore

-- The arithmetic judgment records only net change, prediction and residual bounds.
def Band (delta prediction lo hi : Int) : Prop :=
  lo≤delta-prediction ∧ delta-prediction≤hi

theorem add_bands {a b p q l u L U : Int}
    (h : Band a p l u) (k : Band b q L U) :
    Band (a+b) (p+q) (l+L) (u+U) := by
  change l+L≤a+b-(p+q) ∧ a+b-(p+q)≤u+U
  have lower := Int.add_le_add h.1 k.1
  have upper := Int.add_le_add h.2 k.2
  constructor <;> omega

theorem transport {a b p l u : Int} (eq : a=b) (h : Band a p l u) :
    Band b p l u := eq ▸ h

theorem cancel_scalar {x y z p l u : Int}
    (h : Band ((y+z)-(x+z)) p l u) : Band (y-x) p l u :=
  transport (show (y+z)-(x+z)=y-x by omega) h

theorem direct_chain {a b c p q l u L U : Int}
    (h : Band (b-a) p l u) (k : Band (c-b) q L U) :
    Band (c-a) (p+q) (l+L) (u+U) :=
  transport (show (b-a)+(c-b)=c-a by omega) (add_bands h k)

-- An interface law, not a global analytic function or an axiom in Lean:
-- clients that have a boundary representation supply its observation law.
structure BoundaryLaw (β : Type) where
  merge : β → β → β
  observe : β → Int
  merge_observation : ∀ a b, observe (merge a b)=observe a+observe b

namespace BoundaryLaw
variable {β : Type} (S : BoundaryLaw β)

def Checked (a b : β) (p l u : Int) : Prop :=
  Band (S.observe b-S.observe a) p l u

theorem join {a b c d : β} {p q l u L U : Int}
    (h : S.Checked a b p l u) (k : S.Checked c d q L U) :
    S.Checked (S.merge a c) (S.merge b d) (p+q) (l+L) (u+U) := by
  change Band (S.observe (S.merge b d)-S.observe (S.merge a c)) _ _ _
  rw [S.merge_observation,S.merge_observation]
  exact transport (show (S.observe b-S.observe a)+(S.observe d-S.observe c)=
    (S.observe b+S.observe d)-(S.observe a+S.observe c) by omega) (add_bands h k)

theorem cut {a b tape : β} {p l u : Int}
    (h : S.Checked (S.merge a tape) (S.merge b tape) p l u) :
    S.Checked a b p l u := by
  change Band (S.observe (S.merge b tape)-S.observe (S.merge a tape)) p l u at h
  rw [S.merge_observation,S.merge_observation] at h
  exact cancel_scalar h

theorem ReexpressBoundary {a b a' b' : β} {p l u : Int}
    (net : S.observe b-S.observe a=S.observe b'-S.observe a')
    (h : S.Checked a b p l u) : S.Checked a' b' p l u := transport net h

-- The same operation works on one packet with two independent columns.
def twoColumn : BoundaryLaw (Int × Int) where
  merge a b := (a.1+b.1,a.2+b.2)
  observe a := a.1-a.2
  merge_observation a b := by dsimp only; omega

theorem two_column_replay :
    twoColumn.Checked (4,1) (9,2) 4 0 0 := by
  change (0:Int)≤7-3-4 ∧ (7-3-4:Int)≤0
  decide

theorem two_column_same_net {x y p lo hi : Int}
    (h : twoColumn.Checked (x,0) (y,0) p lo hi) :
    twoColumn.Checked (x+7,7) (y+11,11) p lo hi := by
  apply twoColumn.ReexpressBoundary _ h
  change y-0-(x-0)=(y+11-11)-(x+7-7)
  omega

end BoundaryLaw


theorem oriented_scaling {d p l u w : Int} (h : Band d p l u) :
    if 0≤w then Band (w*d) (w*p) (w*l) (w*u)
    else Band (w*d) (w*p) (w*u) (w*l) := by
  by_cases w0 : 0≤w
  · rw [if_pos w0]
    have lo := Int.mul_le_mul_of_nonneg_left h.1 w0
    have up := Int.mul_le_mul_of_nonneg_left h.2 w0
    rw [Int.mul_sub] at lo up
    exact ⟨lo,up⟩
  · rw [if_neg w0]
    have wn : w≤0 := by omega
    change w*u≤w*d-w*p ∧ w*d-w*p≤w*l
    rw [←Int.mul_sub]
    exact ⟨Int.mul_le_mul_of_nonpos_left wn h.2, Int.mul_le_mul_of_nonpos_left wn h.1⟩

#print axioms oriented_scaling
#print axioms add_bands
#print axioms cancel_scalar
#print axioms direct_chain
#print axioms BoundaryLaw.cut
#print axioms BoundaryLaw.join
#print axioms BoundaryLaw.two_column_same_net
end ConservationCore

namespace MemorylessSwitch

section Abstract
variable {S O : Type} (read : S → O) (represent : O → S)
variable (roundTrip : ∀ o, read (represent o)=o)

def reset (s : S) : S := represent (read s)

include roundTrip

theorem reset_read (s : S) : read (reset read represent s)=read s :=
  roundTrip (read s)

theorem reset_twice (s : S) : reset read represent (reset read represent s)=reset read represent s :=
  congrArg represent (reset_read read represent roundTrip s)

def Stable (move : S → S) : Prop :=
  ∀ s t, read s=read t → read (move s)=read (move t)

def lower (move : S → S) (o : O) : O := read (move (represent o))

theorem lower_exact (move : S → S) :
    Stable read move ↔ ∀ s, lower read represent move (read s)=read (move s) := by
  constructor
  · intro h s
    exact h (reset read represent s) s (reset_read read represent roundTrip s)
  · intro h s t e
    exact (h s).symm.trans ((congrArg (lower read represent move) e).trans (h t))

theorem lower_unique (move : S → S) (next : O → O)
    (h : ∀ s, next (read s)=read (move s)) (o : O) :
    next o=lower read represent move o := by
  exact (congrArg next (roundTrip o).symm).trans (h (represent o))

theorem lower_composition (f g : S → S)
    (hf : Stable read f) (hg : Stable read g) (s : S) :
    lower read represent f (lower read represent g (read s))=read (f (g s)) := by
  rw [(lower_exact read represent roundTrip g).mp hg s,
      (lower_exact read represent roundTrip f).mp hf (g s)]

theorem relational_reset_iff {R : Type} (allowed : S → R → Prop) :
    (∀ s t, read s=read t → ∀ out, allowed s out ↔ allowed t out) ↔
    (∀ s out, allowed (reset read represent s) out ↔ allowed s out) := by
  constructor
  · intro h s out
    exact h _ _ (reset_read read represent roundTrip s) out
  · intro h s t e out
    have hh : reset read represent s=reset read represent t := congrArg represent e
    rw [←h s out,←h t out,hh]
end Abstract

theorem no_undo_of_collision {S T : Type} (forward : S → T) (undo : T → S)
    (a b : S) (different : a≠b) (merged : forward a=forward b) :
    ¬ (∀ s, undo (forward s)=s) := by
  intro h
  exact different ((h a).symm.trans ((congrArg undo merged).trans (h b)))

def visible : Int × Bool → Int := Prod.fst
def chooseDefault (x : Int) : Int × Bool := (x,false)
def leak (x : Int × Bool) : Int × Bool := (if x.2 then x.1+1 else x.1,false)

theorem present_agreement_not_enough : ¬Stable visible leak := by
  intro h
  have bad := h (0,false) (0,true) rfl
  change (0:Int)=1 at bad
  omega

theorem reset_forgets_without_erasing_visible (x : Int) :
    reset visible chooseDefault (x,false)=reset visible chooseDefault (x,true) ∧
    visible (reset visible chooseDefault (x,true))=x := ⟨rfl,rfl⟩

structure Digest where
  changeSeen : Int
  prediction : Int
  lowerBound : Int
  upperBound : Int

def Valid (d : Digest) : Prop :=
  ConservationCore.Band d.changeSeen d.prediction d.lowerBound d.upperBound

def step (s piece : Digest) : Digest :=
  ⟨s.changeSeen+piece.changeSeen,s.prediction+piece.prediction,
    s.lowerBound+piece.lowerBound,s.upperBound+piece.upperBound⟩

theorem step_preserves (s piece : Digest) (h : Valid s) (hp : Valid piece) :
    Valid (step s piece) := ConservationCore.add_bands h hp

theorem identical_summary_same_rules (s t piece : Digest) (h : s=t) :
    step s piece=step t piece := congrArg (fun a => step a piece) h

theorem exact_updates_commute (s a b : Digest) : step (step s a) b=step (step s b) a := by
  have eq (x y z : Int) : x+y+z=x+z+y := by ac_rfl
  change Digest.mk (s.changeSeen+a.changeSeen+b.changeSeen)
      (s.prediction+a.prediction+b.prediction) (s.lowerBound+a.lowerBound+b.lowerBound)
      (s.upperBound+a.upperBound+b.upperBound) =
    Digest.mk (s.changeSeen+b.changeSeen+a.changeSeen)
      (s.prediction+b.prediction+a.prediction) (s.lowerBound+b.lowerBound+a.lowerBound)
      (s.upperBound+b.upperBound+a.upperBound)
  rw [eq s.changeSeen a.changeSeen b.changeSeen,
      eq s.prediction a.prediction b.prediction,
      eq s.lowerBound a.lowerBound b.lowerBound,
      eq s.upperBound a.upperBound b.upperBound]

#print axioms reset_twice
#print axioms lower_exact
#print axioms lower_composition
#print axioms relational_reset_iff
#print axioms no_undo_of_collision
#print axioms present_agreement_not_enough
#print axioms step_preserves
#print axioms exact_updates_commute
end MemorylessSwitch

