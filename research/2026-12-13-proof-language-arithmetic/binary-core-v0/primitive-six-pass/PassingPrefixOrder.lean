import Init

namespace FreeProofAction

/-- Atomic normal proof bodies in the context x:A, f:A→A.
    The permitted heads are x and one application of f to a body. -/
inductive Body where
  | x : Body
  | app (t : Body) : Body

def interpret {A : Type} (f : A → A) (v : A) : Body → A
  | .x => v
  | .app t => f (interpret f v t)

def splice : Body → Body → Body
  | .x, v => v
  | .app u, v => .app (splice u v)

def substituteArrow : Body → Body → Body
  | .x, _ => .x
  | .app u, v => splice v (substituteArrow u v)

theorem interpret_splice {A : Type} (f : A → A) (x : A) (u v : Body) :
    interpret f x (splice u v) = interpret f (interpret f x v) u := by
  induction u with
  | x => rfl
  | app t ih => exact congrArg f ih

theorem interpret_substitute {A : Type} (f : A → A) (x : A) (u v : Body) :
    interpret f x (substituteArrow u v) =
    interpret (fun y => interpret f y v) x u := by
  induction u with
  | x => rfl
  | app t ih =>
    change interpret f x (splice v (substituteArrow t v)) =
      interpret f (interpret (fun y => interpret f y v) x t) v
    rw [interpret_splice,ih]

theorem self_interpret (u : Body) : interpret Body.app Body.x u = u := by
  induction u with
  | x => rfl
  | app t ih => exact congrArg Body.app ih

theorem observe_iff_equal (u v : Body) :
    (∀ (A : Type) (f : A → A) (x : A), interpret f x u = interpret f x v) ↔ u=v := by
  constructor
  · intro h
    have hh := h Body Body.app Body.x
    rw [self_interpret,self_interpret] at hh
    exact hh
  · intro h
    subst v
    intro A f x
    rfl

theorem splice_assoc (u v w : Body) : splice (splice u v) w = splice u (splice v w) := by
  induction u with
  | x => rfl
  | app t ih => exact congrArg Body.app ih

theorem interpret_congr {A : Type} {f g : A → A} (h : ∀ y, f y=g y)
    (x : A) (u : Body) : interpret f x u=interpret g x u := by
  induction u with
  | x => rfl
  | app t ih =>
    change f (interpret f x t) = g (interpret g x t)
    rw [ih,h]

theorem substitute_assoc (u v w : Body) :
    substituteArrow (substituteArrow u v) w =
    substituteArrow u (substituteArrow v w) := by
  apply (observe_iff_equal _ _).mp
  intro A f x
  rw [interpret_substitute,interpret_substitute,interpret_substitute]
  apply interpret_congr
  intro y
  exact (interpret_substitute f y v w).symm

#print axioms interpret_splice
#print axioms interpret_substitute
#print axioms observe_iff_equal
#print axioms splice_assoc
#print axioms substitute_assoc

def unit : Body := .app .x
def double : Body := .app unit

def FactorsInto (u v : Body) : Prop := ∃ k, substituteArrow u k=v
def Irreducible (v : Body) : Prop :=
  v≠.x ∧ v≠unit ∧ ∀ u, FactorsInto u v → u=unit ∨ u=v

theorem splice_zero_right (a : Body) : splice a .x = a := by
  induction a with
  | x => rfl
  | app a ih => exact congrArg Body.app ih

theorem mul_zero_right (a : Body) : substituteArrow a .x = .x := by
  induction a with
  | x => rfl
  | app a ih => exact ih

theorem mul_unit_right (a : Body) : substituteArrow a unit = a := by
  induction a with
  | x => rfl
  | app a ih => exact congrArg Body.app ih

theorem splice_ne_x {b : Body} (a : Body) (hb : b≠.x) : splice a b≠.x := by
  cases a with
  | x => exact hb
  | app a => intro h; cases h

theorem applied_product_ne_x (a v : Body) (hv : v≠.x) :
    substituteArrow (.app a) v≠.x := by
  cases v with
  | x => exact False.elim (hv rfl)
  | app v => intro h; cases h

theorem double_irreducible : Irreducible double := by
  unfold Irreducible
  constructor
  · intro h
    cases h
  constructor
  · intro h
    cases h
  intro u hu
  obtain ⟨k,h⟩ := hu
  cases k with
  | x =>
    rw [mul_zero_right] at h
    cases h
  | app k =>
    cases k with
    | x => exact Or.inr ((mul_unit_right u).symm.trans h)
    | app k =>
      cases u with
      | x => cases h
      | app u =>
        cases u with
        | x => exact Or.inl rfl
        | app u =>
          have hh : .app (.app (splice k (substituteArrow (.app u) (.app (.app k))))) =
              Body.app (Body.app Body.x) := h
          have hc : splice k (substituteArrow (.app u) (.app (.app k)))=Body.x :=
            Body.app.inj (Body.app.inj hh)
          exact False.elim (splice_ne_x k (applied_product_ne_x u _ (fun h => by cases h)) hc)

#print axioms double_irreducible
end FreeProofAction

namespace FreeProofAction

/-- Remove the attempted unary prefix; return the exact unmatched suffix. -/
def cut : Body → Body → Option Body
  | .x, v => some v
  | .app _, .x => none
  | .app u, .app v => cut u v

theorem cut_iff_splice (u v w : Body) : cut u v = some w ↔ splice u w = v := by
  induction u generalizing v with
  | x =>
    change some v = some w ↔ w = v
    constructor
    · intro h
      exact (Option.some.inj h).symm
    · intro h
      exact congrArg some h.symm
  | app u ih =>
    cases v with
    | x =>
      constructor
      · intro h
        cases h
      · intro h
        cases h
    | app v =>
      change cut u v = some w ↔ Body.app (splice u w) = Body.app v
      constructor
      · intro h
        exact congrArg Body.app ((ih v).mp h)
      · intro h
        exact (ih v).mpr (Body.app.inj h)

theorem cut_compare (u v : Body) :
    (∃ w, cut u v = some w) ∨ (∃ w, cut v u = some w) := by
  induction u generalizing v with
  | x => exact Or.inl ⟨v, rfl⟩
  | app u ih =>
    cases v with
    | x => exact Or.inr ⟨.app u, rfl⟩
    | app v => exact ih v

theorem suffix_unique {u v w z : Body}
    (h : splice u w = v) (g : splice u z = v) : w = z :=
  Option.some.inj (((cut_iff_splice u v w).mpr h).symm.trans
    ((cut_iff_splice u v z).mpr g))

#print axioms cut_iff_splice
#print axioms cut_compare
#print axioms suffix_unique

end FreeProofAction

namespace FreeProofAction

theorem splice_right_app (u v : Body) :
    splice u (.app v) = .app (splice u v) := by
  induction u with
  | x => rfl
  | app u ih => exact congrArg Body.app ih

theorem splice_comm (u v : Body) : splice u v = splice v u := by
  induction u with
  | x => exact (splice_zero_right v).symm
  | app u ih =>
    change .app (splice u v) = splice v (.app u)
    rw [splice_right_app,ih]

structure SplitState where
  q : Body
  r : Body
  left : Body

/-- The positive divisor is app d. No clock, phase order, Nat, or div is input. -/
def splitStep (d : Body) (s : SplitState) : SplitState :=
  match s.left with
  | .x => ⟨.app s.q, .x, d⟩
  | .app l => ⟨s.q, .app s.r, l⟩

def split (d : Body) : Body → SplitState
  | .x => ⟨.x, .x, d⟩
  | .app n => splitStep d (split d n)

def SplitOK (d n : Body) (s : SplitState) : Prop :=
  splice (.app s.left) s.r = .app d ∧
  splice (substituteArrow s.q (.app d)) s.r = n

theorem splitStep_ok (d n : Body) (s : SplitState) (h : SplitOK d n s) :
    SplitOK d (.app n) (splitStep d s) := by
  cases s with
  | mk q r l =>
    obtain ⟨hr,hn⟩ := h
    change splice (.app l) r = .app d at hr
    change splice (substituteArrow q (.app d)) r = n at hn
    cases l with
    | x =>
      have eqr : r = d := Body.app.inj hr
      subst r
      constructor
      · change Body.app (splice d .x) = .app d
        rw [splice_zero_right]
      · change splice (Body.app (splice d (substituteArrow q (.app d)))) .x = .app n
        rw [splice_zero_right]
        rw [splice_comm d (substituteArrow q (.app d)),hn]
    | app l =>
      constructor
      · change splice (.app l) (.app r) = .app d
        rw [splice_right_app]
        exact hr
      · change splice (substituteArrow q (.app d)) (.app r) = .app n
        rw [splice_right_app, hn]

theorem split_ok (d n : Body) : SplitOK d n (split d n) := by
  induction n with
  | x =>
    constructor
    · change Body.app (splice d .x) = .app d
      rw [splice_zero_right]
    · rfl
  | app n ih => exact splitStep_ok d n (split d n) ih

theorem split_exists (d n : Body) :
    ∃ q r l : Body,
      splice (substituteArrow q (.app d)) r = n ∧
      splice (.app l) r = .app d := by
  let s := split d n
  exact ⟨s.q,s.r,s.left,(split_ok d n).2,(split_ok d n).1⟩

#print axioms split_ok
#print axioms split_exists
end FreeProofAction

namespace FreeProofAction

theorem scale_splice (u v m : Body) :
    substituteArrow (splice u v) m =
    splice (substituteArrow u m) (substituteArrow v m) := by
  induction u with
  | x => rfl
  | app u ih =>
    change splice m (substituteArrow (splice u v) m) =
      splice (splice m (substituteArrow u m)) (substituteArrow v m)
    rw [ih,splice_assoc]

theorem no_proper_append (u t : Body) : splice u (.app t) ≠ u := by
  induction u with
  | x => intro h; cases h
  | app u ih => intro h; exact ih (Body.app.inj h)

theorem remainder_not_overflow {l r m t : Body}
    (h : splice (.app l) r = m) (e : splice m t = r) : False := by
  have hh : splice r (.app (splice l t)) = r := by
    calc
      _ = splice r (splice (.app l) t) := rfl
      _ = splice (splice r (.app l)) t := (splice_assoc ..).symm
      _ = splice m t := by rw [splice_comm r (.app l),h]
      _ = r := e
  exact no_proper_append r _ hh

theorem quotient_unique {m q q' r r' l l' : Body}
    (h : splice (substituteArrow q m) r = splice (substituteArrow q' m) r')
    (hr : splice (.app l) r = m) (hr' : splice (.app l') r' = m) :
    q = q' := by
  have no_smaller : ∀ {a b v w k l : Body},
      splice a (.app k) = b →
      splice (substituteArrow a m) v = splice (substituteArrow b m) w →
      splice (.app l) v = m → False := by
    intro a b v w k l hh he hv
    rw [←hh,scale_splice,splice_assoc] at he
    have he' : v = splice (substituteArrow (.app k) m) w :=
      suffix_unique rfl he.symm
    change v = splice (splice m (substituteArrow k m)) w at he'
    rw [splice_assoc] at he'
    exact remainder_not_overflow hv he'.symm
  rcases cut_compare q q' with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hcut := (cut_iff_splice q q' k).mp hk
    cases k with
    | x => rwa [splice_zero_right] at hcut
    | app k => exact False.elim (no_smaller hcut h hr)
  · have hcut := (cut_iff_splice q' q k).mp hk
    cases k with
    | x =>
      rw [splice_zero_right] at hcut
      exact hcut.symm
    | app k => exact False.elim (no_smaller hcut h.symm hr')

theorem split_unique {d n q r l : Body}
    (h : SplitOK d n ⟨q,r,l⟩) :
    q = (split d n).q ∧ r = (split d n).r := by
  have e := split_ok d n
  have hq : q = (split d n).q := quotient_unique (h.2.trans e.2.symm) h.1 e.1
  constructor
  · exact hq
  · have hh : splice (substituteArrow q (.app d)) ((split d n).r) = n := by
      rw [hq]
      exact e.2
    exact suffix_unique h.2 hh

#print axioms split_unique
end FreeProofAction

namespace FreeProofAction
/-- The divisibility predicate is a substitution witness, not a primitive. -/
theorem scale_comm : ∀ u v : Body, substituteArrow u v = substituteArrow v u := by
  have rightApp : ∀ u v : Body, substituteArrow u (.app v) =
      splice u (substituteArrow u v) := by
    intro u v
    induction u with
    | x => rfl
    | app u ih =>
      simp only [substituteArrow, ih, splice]
      apply congrArg Body.app
      rw [←splice_assoc, splice_comm v u,splice_assoc]
  intro u v
  induction u with
  | x => exact (mul_zero_right v).symm
  | app u ih =>
    change splice v (substituteArrow u v) = substituteArrow v (.app u)
    rw [rightApp,ih]

theorem factors_iff_zero (d n : Body) :
    FactorsInto (.app d) n ↔ (split d n).r = .x := by
  constructor
  · rintro ⟨q,hq⟩
    have hh : SplitOK d n ⟨q,.x,d⟩ := by
      constructor
      · change Body.app (splice d .x) = .app d
        rw [splice_zero_right]
      · change splice (substituteArrow q (.app d)) .x = n
        rw [splice_zero_right, scale_comm q (.app d), hq]
    exact (split_unique hh).2.symm
  · intro h
    have e := (split_ok d n).2
    rw [h,splice_zero_right] at e
    exact ⟨(split d n).q, (scale_comm (.app d) (split d n).q).trans e⟩
#print axioms factors_iff_zero
end FreeProofAction

namespace FreeProofAction

def SignedEq (p n p' n' : Body) : Prop := splice p n' = splice p' n

theorem signed_canonical_exists (p n : Body) :
    (∃ d, SignedEq p n d .x) ∨ (∃ d, SignedEq p n .x d) := by
  rcases cut_compare n p with ⟨d,h⟩ | ⟨d,h⟩
  · refine Or.inl ⟨d,?_⟩
    unfold SignedEq
    rw [splice_zero_right,splice_comm d n]
    exact ((cut_iff_splice n p d).mp h).symm
  · refine Or.inr ⟨d,?_⟩
    exact (cut_iff_splice p n d).mp h

theorem signed_canonical_glue {p n d e : Body}
    (h : SignedEq p n d .x) (k : SignedEq p n .x e) :
    d = .x ∧ e = .x := by
  unfold SignedEq at h k
  rw [splice_zero_right] at h
  change splice p e = n at k
  have he : splice n (splice d e) = n := by
    rw [←splice_assoc, splice_comm n d,←h,k]
  cases d with
  | x =>
    cases e with
    | x => exact ⟨rfl,rfl⟩
    | app e => exact False.elim (no_proper_append n e he)
  | app d => exact False.elim (no_proper_append n (splice d e) he)

#print axioms signed_canonical_exists
#print axioms signed_canonical_glue
end FreeProofAction


namespace FreeProofAction
inductive Match : Body → Body → Prop where
  | empty : Match .x .x
  | step : Match a b → Match (.app a) (.app b)

theorem matchSelf (t : Body) : Match t t := by
  induction t with
  | x => exact .empty
  | app t ih => exact .step ih

theorem spliceMatch {a b c d : Body} (h : Match a b) (j : Match c d) :
    Match (splice a c) (splice b d) := by
  induction h with
  | empty => exact j
  | step h ih => exact .step ih

theorem substituteMatch {a b c d : Body} (h : Match a b) (j : Match c d) :
    Match (substituteArrow a c) (substituteArrow b d) := by
  induction h with
  | empty => exact .empty
  | step h ih => exact spliceMatch j ih

/-- A phrase is consumed one constructor at a time; no new arithmetic
    operation or equality premise appears in the passing rules. -/
inductive Pass : Body → Body → Body → Prop where
  | stop : Pass .x seed seed
  | next : Pass phrase seed output → Pass (.app phrase) seed (.app output)

theorem passSplice (a b : Body) : Pass a b (splice a b) := by
  induction a with
  | x => exact .stop
  | app a ih => exact .next ih

theorem passRespects {a b s t u v : Body} (h : Match a b) (seeds : Match s t)
    (p : Pass a s u) (q : Pass b t v) : Match u v := by
  induction h generalizing u v with
  | empty => cases p; cases q; exact seeds
  | step h ih =>
    cases p with
    | next p =>
      cases q with
      | next q => exact .step (ih p q)

theorem passCompose {a b s t u : Body} (first : Pass b s t)
    (next : Pass a t u) : Pass (splice a b) s u := by
  induction next with
  | stop => exact first
  | next p ih => exact .next (ih first)

/-- Fusion expressed entirely as passing judgments, without a splice symbol
    in the theorem's signature. -/
theorem passFusion {a b c s t u : Body} (join : Pass a b c)
    (first : Pass b s t) (next : Pass a t u) : Pass c s u := by
  induction join generalizing u with
  | stop => cases next; exact first
  | next p ih =>
    cases next with
    | next q => exact .next (ih first q)

/-- Optional Lean equality adapter, not used by the intrinsic results. -/
theorem match_eq_iff (a b : Body) : Match a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | step h ih => exact congrArg Body.app ih
  · intro h
    subst b
    exact matchSelf a

#print axioms spliceMatch
#print axioms substituteMatch
#print axioms passRespects
#print axioms passFusion
#print axioms passCompose
#print axioms match_eq_iff
end FreeProofAction

namespace FreeProofAction.PassingOrder
open FreeProofAction

def Prefix (u v : Body) : Prop := ∃ r, Pass u r v
def Strict (u v : Body) : Prop := ∃ r, Pass u (.app r) v

/-- The returned tag and any unmatched suffix are computational data.
    Passing/structural-match proofs certify the selected branch. -/
inductive Compare : Body → Body → Type where
  | tied {u v} : Match u v → Compare u v
  | smaller {u v} (rest : Body) : Pass u (.app rest) v → Compare u v
  | larger {u v} (rest : Body) : Pass v (.app rest) u → Compare u v

def inspect : (u v : Body) → Compare u v
  | .x, .x => .tied .empty
  | .x, .app v => .smaller v .stop
  | .app u, .x => .larger u .stop
  | .app u, .app v =>
    match inspect u v with
    | .tied h => .tied (.step h)
    | .smaller r h => .smaller r (.next h)
    | .larger r h => .larger r (.next h)

theorem zero_pass_match {u v : Body} (h : Pass u .x v) : Match u v := by
  induction u generalizing v with
  | x => cases h; exact .empty
  | app u ih =>
    cases h with
    | next p => exact .step (ih p)

theorem match_zero_pass {u v : Body} (h : Match u v) : Pass u .x v := by
  induction h with
  | empty => exact .stop
  | step h ih => exact .next ih

theorem match_reverse {u v : Body} (h : Match u v) : Match v u := by
  induction h with
  | empty => exact .empty
  | step h ih => exact .step ih

/-- Re-pass the old unmatched tail at the next seed. This removes even the
    splice symbol from the interface's composition law. -/
theorem repass_tail {u r v s w : Body} (p : Pass u r v) (q : Pass v s w) :
    ∃ a, Pass r s a ∧ Pass u a w := by
  induction p generalizing s w with
  | stop => exact ⟨w,q,.stop⟩
  | next p ih =>
    cases q with
    | next q =>
      obtain ⟨a,ha,hb⟩ := ih q
      exact ⟨a,ha,.next hb⟩

theorem prefix_refl (u : Body) : Prefix u u := ⟨.x,match_zero_pass (matchSelf u)⟩

theorem prefix_trans {u v w : Body} (h : Prefix u v) (k : Prefix v w) : Prefix u w := by
  obtain ⟨r,p⟩ := h
  obtain ⟨s,q⟩ := k
  obtain ⟨a,_,ha⟩ := repass_tail p q
  exact ⟨a,ha⟩

theorem prefix_total (u v : Body) : Prefix u v ∨ Prefix v u := by
  cases inspect u v with
  | tied h => exact Or.inl ⟨.x,match_zero_pass h⟩
  | smaller r h => exact Or.inl ⟨.app r,h⟩
  | larger r h => exact Or.inr ⟨.app r,h⟩

private theorem no_growth (u r : Body) (p : Pass u (.app r) u) : False := by
  induction u with
  | x => cases p
  | app u ih =>
    cases p with
    | next h => exact ih h

theorem strict_no_reverse {u v : Body} (h : Strict u v) (k : Prefix v u) : False := by
  obtain ⟨r,p⟩ := h
  obtain ⟨s,q⟩ := k
  obtain ⟨a,ha,hb⟩ := repass_tail p q
  cases ha with
  | next t => exact no_growth u _ hb

theorem antisymm_as_match {u v : Body} (h : Prefix u v) (k : Prefix v u) : Match u v := by
  obtain ⟨r,p⟩ := h
  cases r with
  | x => exact zero_pass_match p
  | app r => exact False.elim (strict_no_reverse ⟨r,p⟩ k)

theorem prefix_mutual_iff_match {u v : Body} : (Prefix u v ∧ Prefix v u) ↔ Match u v := by
  constructor
  · rintro ⟨h,k⟩; exact antisymm_as_match h k
  · intro h
    exact ⟨⟨.x,match_zero_pass h⟩,⟨.x,match_zero_pass (match_reverse h)⟩⟩

theorem suffix_agreement {u r s v : Body} (h : Pass u r v) (k : Pass u s v) :
    Match r s := by
  induction h generalizing s with
  | stop => cases k; exact matchSelf _
  | next h ih =>
    cases k with
    | next k => exact ih k

/-- Passing a common phrase at both starts neither creates nor destroys a prefix. -/
theorem prefix_common_phrase {b u v u' v' : Body} (p : Pass b u u') (q : Pass b v v') :
    Prefix u' v' ↔ Prefix u v := by
  induction p generalizing v v' with
  | stop => cases q; exact Iff.rfl
  | next p ih =>
    cases q with
    | next q =>
      constructor
      · rintro ⟨r,k⟩
        cases k with
        | next k => exact (ih q).mp ⟨r,k⟩
      · intro h
        obtain ⟨r,k⟩ := (ih q).mpr h
        exact ⟨r,.next k⟩

private theorem push_seed {u s v : Body} (p : Pass u s v) : Pass u (.app s) (.app v) := by
  induction p with
  | stop => exact .stop
  | next p ih => exact .next ih

private theorem pull_seed {u s v : Body} (p : Pass u (.app s) v) :
    Pass (.app u) s v := by
  induction u generalizing v with
  | x => cases p; exact .next .stop
  | app u ih =>
    cases p with
    | next q => exact .next (ih q)

theorem strict_iff_succ_prefix {u v : Body} : Strict u v ↔ Prefix (.app u) v := by
  constructor
  · rintro ⟨s,p⟩
    exact ⟨s,pull_seed p⟩
  · rintro ⟨s,p⟩
    cases p with
    | next h => exact ⟨s,push_seed h⟩

theorem no_gap {u v : Body} (h : Strict u v) (k : Prefix v (.app u)) :
    Match v (.app u) := antisymm_as_match k (strict_iff_succ_prefix.mp h)

/-- Separate optional reflection into the older splice/equality model. -/
theorem pass_iff_splice_eq {u r v : Body} : Pass u r v ↔ splice u r=v := by
  constructor
  · intro p
    induction p with
    | stop => rfl
    | next p ih => exact congrArg Body.app ih
  · intro h
    subst v
    exact passSplice u r

/- Totality is a unary-constructor fact, not a consequence of mere passing. -/
namespace BinaryObstruction
inductive Phrase where
  | hole : Phrase
  | red : Phrase → Phrase
  | blue : Phrase → Phrase

inductive Run : Phrase → Phrase → Phrase → Prop where
  | stop : Run .hole s s
  | red : Run p s r → Run (.red p) s (.red r)
  | blue : Run p s r → Run (.blue p) s (.blue r)

def Precedes (p q : Phrase) : Prop := ∃ t, Run p t q

theorem incomparable : ¬ Precedes (.red .hole) (.blue .hole) ∧
    ¬ Precedes (.blue .hole) (.red .hole) := by
  constructor <;> rintro ⟨_,h⟩ <;> cases h
end BinaryObstruction

#print axioms inspect
#print axioms repass_tail
#print axioms prefix_total
#print axioms antisymm_as_match
#print axioms suffix_agreement
#print axioms prefix_common_phrase
#print axioms strict_iff_succ_prefix
#print axioms no_gap
#print axioms pass_iff_splice_eq
#print axioms BinaryObstruction.incomparable
end FreeProofAction.PassingOrder
