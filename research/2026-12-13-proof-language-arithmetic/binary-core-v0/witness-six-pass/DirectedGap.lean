import Init

namespace ConstructorMatch

inductive Body where
  | x : Body
  | app : Body → Body

open Body

/-- Synchronized constructors; no equality witness is carried. -/
inductive Match : Body → Body → Type where
  | base : Match x x
  | step {u v : Body} : Match u v → Match (app u) (app v)

namespace Match

def reflexive : (u : Body) → Match u u
  | .x => .base
  | .app u => .step (reflexive u)

def symmetric : {u v : Body} → Match u v → Match v u
  | _, _, .base => .base
  | _, _, .step h => .step (symmetric h)

def transitive : {u v w : Body} → Match u v → Match v w → Match u w
  | _, _, _, .base, .base => .base
  | _, _, _, .step h, .step k => .step (transitive h k)

/-- Synchronous constructor inversion is the cancellation step. -/
def unstep {u v : Body} : Match (app u) (app v) → Match u v
  | .step h => h

def no_base_step {u : Body} : Match x (app u) → False
  | h => nomatch h

def no_step_base {u : Body} : Match (app u) x → False
  | h => nomatch h

end Match

def splice : Body → Body → Body
  | .x, v => v
  | .app u, v => .app (splice u v)

def substitute : Body → Body → Body
  | .x, _ => .x
  | .app u, f => splice f (substitute u f)

def splice_congruence : {u v a b : Body} →
    Match u v → Match a b → Match (splice u a) (splice v b)
  | _, _, _, _, .base, k => k
  | _, _, _, _, .step h, k => .step (splice_congruence h k)

def substitute_congruence : {u v a b : Body} →
    Match u v → Match a b → Match (substitute u a) (substitute v b)
  | _, _, _, _, .base, _ => .base
  | _, _, _, _, .step h, k => splice_congruence k (substitute_congruence h k)

def splice_left_cancel {a b : Body} :
    (u : Body) → Match (splice u a) (splice u b) → Match a b
  | .x, h => h
  | .app u, h => splice_left_cancel u (Match.unstep h)

def right_unit : (u : Body) → Match (splice u x) u
  | .x => .base
  | .app u => .step (right_unit u)

def app_on_right : (u s : Body) → Match (splice u (app s)) (app (splice u s))
  | .x, s => Match.reflexive (app s)
  | .app u, s => .step (app_on_right u s)

def splice_right_cancel {u v : Body} :
    (s : Body) → Match (splice u s) (splice v s) → Match u v
  | .x, h =>
    Match.transitive (Match.symmetric (right_unit u)) (Match.transitive h (right_unit v))
  | .app s, h =>
    splice_right_cancel s (Match.unstep
      (Match.transitive (Match.symmetric (app_on_right u s))
        (Match.transitive h (app_on_right v s))))

/-- A proper free prefix cannot be restored to its former size. -/
def no_append_self : (u t : Body) → Match u (splice u (app t)) → False
  | .x, _, h => Match.no_base_step h
  | .app u, t, h => no_append_self u t (Match.unstep h)

theorem left_iff (u a b : Body) :
    Nonempty (Match (splice u a) (splice u b)) ↔ Nonempty (Match a b) :=
  ⟨fun ⟨h⟩ => ⟨splice_left_cancel u h⟩,
   fun ⟨h⟩ => ⟨splice_congruence (Match.reflexive u) h⟩⟩

theorem right_iff (s u v : Body) :
    Nonempty (Match (splice u s) (splice v s)) ↔ Nonempty (Match u v) :=
  ⟨fun ⟨h⟩ => ⟨splice_right_cancel s h⟩,
   fun ⟨h⟩ => ⟨splice_congruence h (Match.reflexive s)⟩⟩

#print axioms Match.reflexive
#print axioms Match.symmetric
#print axioms Match.transitive
#print axioms Match.unstep
#print axioms splice_congruence
#print axioms substitute_congruence
#print axioms splice_left_cancel
#print axioms splice_right_cancel
#print axioms no_append_self
#print axioms left_iff
#print axioms right_iff

end ConstructorMatch

namespace ConstructorMatch

/-- A finite failed comparison carries the first opposing constructors. -/
inductive Miss : Body → Body → Type where
  | left {u : Body} : Miss Body.x (Body.app u)
  | right {u : Body} : Miss (Body.app u) Body.x
  | step {u v : Body} : Miss u v → Miss (Body.app u) (Body.app v)

def conflict : {u v : Body} → Match u v → Miss u v → False
  | _, _, .base, h => nomatch h
  | _, _, .step m, .step n => conflict m n

def compare : (u v : Body) → Sum (Match u v) (Miss u v)
  | .x, .x => .inl .base
  | .x, .app _ => .inr .left
  | .app _, .x => .inr .right
  | .app u, .app v => match compare u v with
    | .inl h => .inl (.step h)
    | .inr h => .inr (.step h)

def from_refusal {u v : Body} (n : Match u v → False) : Miss u v :=
  match compare u v with
  | .inl h => False.elim (n h)
  | .inr h => h

theorem match_or_refusal (u v : Body) :
    Nonempty (Match u v) ∨ (Match u v → False) :=
  match compare u v with
  | .inl h => .inl ⟨h⟩
  | .inr h => .inr (fun m => conflict m h)

#print axioms compare
#print axioms conflict
#print axioms from_refusal
#print axioms match_or_refusal

end ConstructorMatch

namespace ConstructorMatch
open Body

/-- A directed sign certificate contains the actual nonempty suffix. -/
structure Ahead (u v : Body) where
  gap : Body
  witness : Match (splice u (app gap)) v

inductive Difference (u v : Body) : Type where
  | same : Match u v → Difference u v
  | left : Ahead u v → Difference u v
  | right : Ahead v u → Difference u v

def Miss.directed : {u v : Body} → Miss u v → Sum (Ahead u v) (Ahead v u)
  | _, _, @Miss.left a => .inl ⟨a, Match.reflexive (app a)⟩
  | _, _, @Miss.right a => .inr ⟨a, Match.reflexive (app a)⟩
  | _, _, .step h =>
    match Miss.directed h with
    | .inl a => .inl ⟨a.gap, .step a.witness⟩
    | .inr a => .inr ⟨a.gap, .step a.witness⟩

/-- Generates a difference on any two supplied finite bodies. -/
def compareWithGap (u v : Body) : Difference u v :=
  match compare u v with
  | .inl m => .same m
  | .inr n =>
    match n.directed with
    | .inl a => .left a
    | .inr a => .right a

def splice_assoc_match : (u a b : Body) →
    Match (splice (splice u a) b) (splice u (splice a b))
  | .x, a, b => Match.reflexive (splice a b)
  | .app u, a, b => .step (splice_assoc_match u a b)

/-- One finite supplied gap both decides the sign and excludes equality. -/
def Ahead.exclude_same {u v : Body} (a : Ahead u v) (m : Match u v) : False :=
  no_append_self u a.gap (Match.transitive m (Match.symmetric a.witness))

def Ahead.exclude_reverse {u v : Body} (a : Ahead u v) (b : Ahead v u) : False :=
  let h := Match.transitive
    (splice_congruence a.witness (Match.reflexive (app b.gap))) b.witness
  no_append_self u (splice a.gap (app b.gap))
    (Match.transitive (Match.symmetric h) (splice_assoc_match u (app a.gap) (app b.gap)))

def Ahead.gap_unique {u v : Body} (a b : Ahead u v) : Match a.gap b.gap :=
  Match.unstep (splice_left_cancel u (Match.transitive a.witness (Match.symmetric b.witness)))

/-- Independently running comparison cannot change the reported sign of
    a supplied witness; it returns an equivalent gap without its trace. -/
def certifyAhead {u v : Body} (a : Ahead u v) :
    match compareWithGap u v with
    | .left b => Match a.gap b.gap
    | .same _ => Empty
    | .right _ => Empty :=
  match compareWithGap u v with
  | .left b => a.gap_unique b
  | .same h => False.elim (a.exclude_same h)
  | .right b => False.elim (a.exclude_reverse b)

#print axioms compareWithGap
#print axioms Ahead.exclude_same
#print axioms Ahead.exclude_reverse
#print axioms Ahead.gap_unique
#print axioms certifyAhead
end ConstructorMatch
