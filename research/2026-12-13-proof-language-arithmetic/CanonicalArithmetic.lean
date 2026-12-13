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

/-- Finite prefix order, defined only by splicing proof bodies. -/
def PrefixLE (u v : Body) : Prop := ∃ tail : Body, splice u tail=v

theorem prefix_refl (u : Body) : PrefixLE u u := ⟨.x,splice_zero_right u⟩

theorem zero_prefix (u : Body) : PrefixLE .x u := ⟨u,rfl⟩

theorem prefix_antisymm {a b : Body} (h : PrefixLE a b) (g : PrefixLE b a) : a=b := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := g
  cases t with
  | x => exact (splice_zero_right a).symm.trans ht
  | app t =>
    have hh : splice a (.app (splice t s))=a := by
      change splice a (splice (.app t) s)=a
      rw [← splice_assoc,ht]
      exact hs
    exact False.elim (no_proper_append a _ hh)

theorem prefix_app_right {a b : Body} (h : PrefixLE a b) : PrefixLE a (.app b) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨.app t,(splice_right_app a t).trans (congrArg Body.app ht)⟩

/-- A new head adds one and only one place to the earlier prefix scan. -/
theorem prefix_next_dichotomy (a b : Body) : PrefixLE a b ∨ PrefixLE (.app b) a := by
  rcases cut_compare a b with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact Or.inl ⟨k,(cut_iff_splice a b k).mp hk⟩
  · have h := (cut_iff_splice b a k).mp hk
    cases k with
    | x =>
      have e : b=a := (splice_zero_right b).symm.trans h
      exact Or.inl (e.symm ▸ prefix_refl a)
    | app k => exact Or.inr ⟨k,(splice_right_app b k).symm.trans h⟩

theorem prefix_zero_only {a : Body} (h : PrefixLE a .x) : a=.x :=
  prefix_antisymm h (zero_prefix _)

theorem factor_prefix_of_nonzero {a n : Body}
    (h : FactorsInto a n) (hn : n≠.x) : PrefixLE a n := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | x => exact False.elim (hn (hk.symm.trans (mul_zero_right a)))
  | app k =>
    exact ⟨substituteArrow k a,(scale_comm (.app k) a).trans hk⟩

theorem factors_trans {a b c : Body} (h : FactorsInto a b) (k : FactorsInto b c) :
    FactorsInto a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨substituteArrow u v,(substitute_assoc a u v).symm.trans
    ((congrArg (fun t => substituteArrow t v) hu).trans hv)⟩

/-- Equality comparison for the two constructors; no integer interpretation. -/
def bodyEq : (a b : Body) → Decidable (a=b)
  | .x,.x => isTrue rfl
  | .x,.app _ => isFalse (by intro h; cases h)
  | .app _, .x => isFalse (by intro h; cases h)
  | .app a,.app b =>
    match bodyEq a b with
    | isTrue h => isTrue (congrArg Body.app h)
    | isFalse h => isFalse (fun e => h (Body.app.inj e))

def factorDecision (a n : Body) : Decidable (FactorsInto a n) :=
  match a with
  | .x =>
    match bodyEq n .x with
    | isTrue h => isTrue ⟨.x,h.symm⟩
    | isFalse h => isFalse (by rintro ⟨k,hk⟩; exact h hk.symm)
  | .app a =>
    let _ : Decidable ((split a n).r = Body.x) := bodyEq _ .x
    decidable_of_iff _ ((factors_iff_zero a n).symm)

def CandidateFactor (a n : Body) : Prop := a≠.x ∧ a≠unit ∧ FactorsInto a n

def candidateDecision (a n : Body) : Decidable (CandidateFactor a n) :=
  let _ : Decidable (a=Body.x) := bodyEq a .x
  let _ : Decidable (a=unit) := bodyEq a unit
  let _ : Decidable (FactorsInto a n) := factorDecision a n
  inferInstanceAs (Decidable (a≠.x ∧ a≠unit ∧ FactorsInto a n))

/-- All misses are certified on the scanned prefix; a hit is globally least. -/
inductive PrefixScan (P : Body → Prop) (b : Body) : Type where
  | hit (p : Body) (ok : P p) (within : PrefixLE p b)
      (least : ∀ q, P q → PrefixLE p q)
  | miss (none : ∀ q, PrefixLE q b → ¬P q)

def scanPrefix (P : Body → Prop) (dec : ∀ a, Decidable (P a)) :
    (b : Body) → PrefixScan P b
  | .x =>
    match dec .x with
    | isTrue h => .hit .x h (prefix_refl _) (fun q _ok => zero_prefix q)
    | isFalse h => .miss (fun q hq hP => h (prefix_zero_only hq ▸ hP))
  | .app b =>
    match scanPrefix P dec b with
    | .hit p ok within least => .hit p ok (prefix_app_right within) least
    | .miss no =>
      match dec (.app b) with
      | isTrue ok =>
        .hit (.app b) ok (prefix_refl _) (fun q hq =>
          (prefix_next_dichotomy q b).elim
            (fun e => False.elim (no q e hq)) id)
      | isFalse bad =>
        .miss (fun q within hq =>
          (prefix_next_dichotomy q b).elim
            (fun e => no q e hq)
            (fun e => bad (prefix_antisymm within e ▸ hq)))

structure LeastIrreducibleFactor (n : Body) where
  prime : Body
  factor : FactorsInto prime n
  irreducible : Irreducible prime
  least : ∀ q, CandidateFactor q n → PrefixLE prime q

/-- The actual factor is selected by constructor recursion on the input
    word. No Nat carrier/rank, choice, or black-box factorization is used. -/
def leastNonunitFactor (n : Body) (hn : n≠.x) (hu : n≠unit) :
    LeastIrreducibleFactor n :=
  match scanPrefix (fun a => CandidateFactor a n) (fun a => candidateDecision a n) n with
  | .miss no => False.elim (no n (prefix_refl n) ⟨hn,hu,⟨unit,mul_unit_right n⟩⟩)
  | .hit p ok _ least => by
    refine ⟨p,ok.2.2,⟨ok.1,ok.2.1,?_⟩,least⟩
    intro u h
    cases bodyEq u unit with
    | isTrue e => exact Or.inl e
    | isFalse e =>
      have ux : u≠.x := by
        intro hz
        obtain ⟨q,eq⟩ := h
        subst u
        exact ok.1 eq.symm
      have hle := least u ⟨ux,e,factors_trans h ok.2.2⟩
      exact Or.inr (prefix_antisymm (factor_prefix_of_nonzero h ok.1) hle)

theorem least_nonunit_factor (n : Body) (hn : n≠.x) (hu : n≠unit) :
    ∃ p, FactorsInto p n ∧ Irreducible p ∧ ∀ q, CandidateFactor q n → PrefixLE p q := by
  let h := leastNonunitFactor n hn hu
  exact ⟨h.prime,h.factor,h.irreducible,h.least⟩

#print axioms prefix_next_dichotomy
#print axioms factor_prefix_of_nonzero
#print axioms scanPrefix
#print axioms candidateDecision
#print axioms leastNonunitFactor
#print axioms least_nonunit_factor
end FreeProofAction

namespace FreeProofAction

def prefixProduct : Body → Body
  | .x => unit
  | .app b => substituteArrow (.app b) (prefixProduct b)

theorem prefixProduct_ne_zero (b : Body) : prefixProduct b ≠ .x := by
  induction b with
  | x => intro h; cases h
  | app b ih => exact applied_product_ne_x b (prefixProduct b) ih

theorem factors_trans_body {u v w : Body}
    (uv : FactorsInto u v) (vw : FactorsInto v w) : FactorsInto u w := by
  obtain ⟨a,ha⟩ := uv
  obtain ⟨b,hb⟩ := vw
  refine ⟨substituteArrow a b,?_⟩
  rw [←substitute_assoc,ha,hb]

theorem prefixProduct_covers {b u w : Body}
    (h : splice u w=b) (hu : u≠.x) : FactorsInto u (prefixProduct b) := by
  induction b generalizing u w with
  | x =>
    cases u with
    | x => exact False.elim (hu rfl)
    | app u => cases h
  | app b ih =>
    cases w with
    | x =>
      rw [splice_zero_right] at h
      subst u
      exact ⟨prefixProduct b,rfl⟩
    | app w =>
      rw [splice_right_app] at h
      have hf : FactorsInto (prefixProduct b) (prefixProduct (.app b)) :=
        ⟨.app b,scale_comm (prefixProduct b) (.app b)⟩
      exact factors_trans_body (ih (Body.app.inj h) hu) hf

theorem product_unit_left_body {u v : Body}
    (h : substituteArrow u v=unit) : u=unit := by
  cases u with
  | x => cases h
  | app u =>
    cases u with
    | x => rfl
    | app u =>
      cases v with
      | x => rw [mul_zero_right] at h; cases h
      | app v =>
        have hp : substituteArrow (.app u) (.app v)≠.x :=
          applied_product_ne_x u (.app v) (fun hh => by cases hh)
        have hh : Body.app (splice v (substituteArrow (.app u) (.app v))) =
            Body.app Body.x := h
        exact False.elim (splice_ne_x v hp (Body.app.inj hh))

theorem mul_splice_right_body (u v w : Body) :
    substituteArrow u (splice v w) =
      splice (substituteArrow u v) (substituteArrow u w) := by
  rw [scale_comm u (splice v w),scale_splice,scale_comm v u,scale_comm w u]

theorem adjacent_common_factor_unit {u v : Body}
    (h : FactorsInto u v) (k : FactorsInto u (.app v)) : u=unit := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  rcases cut_compare a b with ⟨c,hc⟩ | ⟨c,hc⟩
  · have hab := (cut_iff_splice a b c).mp hc
    have hh := congrArg (substituteArrow u) hab
    rw [mul_splice_right_body,ha,hb] at hh
    have hs : splice v unit = .app v := by
      change splice v (.app .x) = .app v
      rw [splice_right_app,splice_zero_right]
    exact product_unit_left_body (suffix_unique hh hs)
  · have hab := (cut_iff_splice b a c).mp hc
    have hh := congrArg (substituteArrow u) hab
    rw [mul_splice_right_body,hb,ha] at hh
    have hv : splice v (.app (substituteArrow u c))=v := by
      rw [splice_right_app]
      exact hh
    exact False.elim (no_proper_append v _ hv)

theorem euclid_body_escape (b p : Body)
    (hp : Irreducible p) (hpf : FactorsInto p (.app (prefixProduct b))) :
    ∃ t, splice b (.app t)=p := by
  have noPrefix : ∀ w, splice p w=b → False := by
    intro w hw
    have hprod := prefixProduct_covers hw hp.1
    exact hp.2.1 (adjacent_common_factor_unit hprod hpf)
  rcases cut_compare b p with ⟨w,hw⟩ | ⟨w,hw⟩
  · have hb := (cut_iff_splice b p w).mp hw
    cases w with
    | x =>
      rw [splice_zero_right] at hb
      exact False.elim (noPrefix .x ((splice_zero_right p).trans hb.symm))
    | app w => exact ⟨w,hb⟩
  · exact False.elim (noPrefix w ((cut_iff_splice p b w).mp hw))

theorem body_irreducibles_unbounded
    (extract : ∀ v : Body, v≠.x → v≠unit →
      ∃ p : Body, Irreducible p ∧ FactorsInto p v) (b : Body) :
    ∃ p t : Body, Irreducible p ∧ splice b (.app t)=p := by
  have hn : Body.app (prefixProduct b)≠.x := fun h => by cases h
  have hu : Body.app (prefixProduct b)≠unit := by
    intro h
    exact prefixProduct_ne_zero b (Body.app.inj h)
  obtain ⟨p,hp,hpf⟩ := extract (.app (prefixProduct b)) hn hu
  obtain ⟨t,ht⟩ := euclid_body_escape b p hp hpf
  exact ⟨p,t,hp,ht⟩

#print axioms prefixProduct_covers
#print axioms adjacent_common_factor_unit
#print axioms euclid_body_escape
#print axioms body_irreducibles_unbounded
end FreeProofAction


namespace FreeProofAction

def escapeInput (b : Body) : Body := .app (prefixProduct b)
theorem escapeInput_ne_zero (b : Body) : escapeInput b ≠ .x := by
  intro h; cases h
theorem escapeInput_ne_unit (b : Body) : escapeInput b ≠ unit := by
  intro h; exact prefixProduct_ne_zero b (Body.app.inj h)

def freshPrime (b : Body) : Body :=
  (leastNonunitFactor (escapeInput b) (escapeInput_ne_zero b) (escapeInput_ne_unit b)).prime

theorem freshPrime_spec (b : Body) :
    Irreducible (freshPrime b) ∧ FactorsInto (freshPrime b) (escapeInput b) ∧
      ∃ t, splice b (.app t)=freshPrime b := by
  let p := leastNonunitFactor (escapeInput b) (escapeInput_ne_zero b) (escapeInput_ne_unit b)
  exact ⟨p.irreducible,p.factor,euclid_body_escape b p.prime p.irreducible p.factor⟩

theorem body_primes_unbounded (b : Body) :
    ∃ p t, Irreducible p ∧ splice b (.app t)=p := by
  obtain ⟨hp,_,t,ht⟩ := freshPrime_spec b
  exact ⟨freshPrime b,t,hp,ht⟩

#print axioms freshPrime
#print axioms freshPrime_spec
#print axioms body_primes_unbounded
end FreeProofAction

namespace FreeProofAction

theorem factor_zero_body (m : Body) : FactorsInto m .x :=
  ⟨.x,mul_zero_right m⟩

theorem factor_scale_right_body {m a : Body} (h : FactorsInto m a) (w : Body) :
    FactorsInto m (substituteArrow a w) :=
  factors_trans h ⟨w,rfl⟩

theorem factor_splice_body {m a b : Body}
    (ha : FactorsInto m a) (hb : FactorsInto m b) : FactorsInto m (splice a b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨splice u v,?_⟩
  rw [mul_splice_right_body,hu,hv]

theorem factor_suffix_body {m a b r : Body}
    (h : splice a r=b) (ha : FactorsInto m a) (hb : FactorsInto m b) :
    FactorsInto m r := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  rcases cut_compare u v with ⟨w,hw⟩ | ⟨w,hw⟩
  · have hh := congrArg (substituteArrow m) ((cut_iff_splice u v w).mp hw)
    rw [mul_splice_right_body,hu,hv] at hh
    exact ⟨w,suffix_unique hh h⟩
  · have hh := congrArg (substituteArrow m) ((cut_iff_splice v u w).mp hw)
    rw [mul_splice_right_body,hv,hu] at hh
    cases r with
    | x => exact factor_zero_body m
    | app r =>
      have hc : splice b (.app (splice (substituteArrow m w) r))=b := by
        rw [← splice_right_app,← splice_assoc,hh]
        exact h
      exact False.elim (no_proper_append b _ hc)

theorem prefix_trans_body {a b c : Body}
    (h : PrefixLE a b) (k : PrefixLE b c) : PrefixLE a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨splice u v,(splice_assoc a u v).symm.trans
    ((congrArg (fun t => splice t v) hu).trans hv)⟩

theorem prefix_strip_app_body {a b : Body}
    (h : PrefixLE (.app a) (.app b)) : PrefixLE a b := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,Body.app.inj hw⟩

theorem split_prefix_successor_body (d a : Body) :
    PrefixLE (.app (split d a).r) (.app d) := by
  refine ⟨(split d a).left,?_⟩
  rw [splice_comm (.app (split d a).r),splice_right_app]
  exact (split_ok d a).1

/-- A positive common factor together with transport of each divisibility
    assertion after scaling by any further proof body. -/
structure EuclidBodyData (a b : Body) where
  g : Body
  positive : g≠.x
  left : FactorsInto g a
  right : FactorsInto g b
  transport : ∀ m w,
    FactorsInto m (substituteArrow a w) →
    FactorsInto m (substituteArrow b w) →
    FactorsInto m (substituteArrow g w)

def euclidBodyZero (a : Body) (ha : a≠.x) : EuclidBodyData a .x :=
  ⟨a,ha,⟨unit,mul_unit_right a⟩,factor_zero_body a,fun _ _ hf _ => hf⟩

def euclidBodyStep (a d : Body) (R : EuclidBodyData (.app d) (split d a).r) :
    EuclidBodyData a (.app d) := by
  let S := split d a
  have hs : splice (substituteArrow S.q (.app d)) S.r=a := (split_ok d a).2
  refine ⟨R.g,R.positive,?_,R.left,?_⟩
  · have hF : FactorsInto R.g (splice (substituteArrow S.q (.app d)) S.r) := by
      rw [scale_comm S.q]
      exact factor_splice_body (factor_scale_right_body R.left S.q) R.right
    exact Eq.mp (congrArg (FactorsInto R.g) hs) hF
  · intro m w hma hmd
    refine R.transport m w hmd ?_
    have hn : splice (substituteArrow (substituteArrow S.q (.app d)) w)
        (substituteArrow S.r w) = substituteArrow a w := by
      rw [←scale_splice,hs]
    have hm : FactorsInto m (substituteArrow (substituteArrow S.q (.app d)) w) := by
      rw [substitute_assoc,scale_comm S.q]
      exact factor_scale_right_body hmd S.q
    exact factor_suffix_body hn hm hma

/-- Fuel is a proof-body prefix bound for the second argument; a recursive
    call consumes exactly one app constructor, without a numerical measure. -/
def euclidBodyFuel : (fuel a b : Body) → PrefixLE b fuel → a≠.x → EuclidBodyData a b
  | .x,a,b,h,hp =>
    (prefix_zero_only h).symm ▸ euclidBodyZero a hp
  | .app fuel,a,.x,_,hp => euclidBodyZero a hp
  | .app fuel,a,.app d,h,_ =>
    euclidBodyStep a d
      (euclidBodyFuel fuel (.app d) (split d a).r
        (prefix_strip_app_body (prefix_trans_body (split_prefix_successor_body d a) h))
        (fun hz => by cases hz))

def euclidBodyData (a b : Body) (ha : a≠.x) : EuclidBodyData a b :=
  euclidBodyFuel b a b (prefix_refl b) ha

theorem irreducible_dvd_mul {p a b : Body} (hp : Irreducible p)
    (h : FactorsInto p (substituteArrow a b)) :
    FactorsInto p a ∨ FactorsInto p b := by
  let R := euclidBodyData p a hp.1
  rcases hp.2.2 R.g R.left with hu | he
  · right
    have hh := R.transport p b ⟨b,rfl⟩ h
    rw [hu] at hh
    change FactorsInto p (splice b .x) at hh
    rwa [splice_zero_right] at hh
  · left
    have hh := R.right
    rwa [he] at hh

#print axioms factor_suffix_body
#print axioms split_prefix_successor_body
#print axioms euclidBodyFuel
#print axioms irreducible_dvd_mul
end FreeProofAction

namespace FreeProofAction

/-- Evaluated solely in the proof-body grammar. -/
def proofBodyQuotient (p n : Body) : Body :=
  match p with
  | .x => .x
  | .app d => (split d n).q

theorem proofBodyQuotient_spec {p n : Body} (hp : p≠.x) (hd : FactorsInto p n) :
    substituteArrow p (proofBodyQuotient p n)=n := by
  cases p with
  | x => exact False.elim (hp rfl)
  | app d =>
    have hr := (factors_iff_zero d n).mp hd
    have h := (split_ok d n).2
    rw [hr,splice_zero_right] at h
    exact (scale_comm _ _).trans h

theorem nonunit_scale_strict_suffix {p q n : Body}
    (hp : p≠.x) (hu : p≠unit) (hq : q≠.x) (he : substituteArrow p q=n) :
    ∃ t, splice q (.app t)=n := by
  cases p with
  | x => exact False.elim (hp rfl)
  | app w =>
    cases w with
    | x => exact False.elim (hu rfl)
    | app r =>
      match e : substituteArrow (.app r) q with
      | .x => exact False.elim (applied_product_ne_x r q hq e)
      | .app t =>
        refine ⟨t,?_⟩
        change splice q (substituteArrow (.app r) q)=n at he
        rw [e] at he
        exact he

theorem strict_suffix_shortens_fuel {q n fuel : Body}
    (h : ∃ t, splice q (.app t)=n) (hf : PrefixLE n (.app fuel)) :
    PrefixLE q fuel := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := hf
  have he : splice q (.app (splice t s)) = .app fuel := by
    change splice q (splice (.app t) s)=.app fuel
    rw [←splice_assoc,ht,hs]
  rw [splice_right_app] at he
  exact ⟨splice t s, Body.app.inj he⟩

structure ProofBodyPrimePeel (n : Body) where
  p : Body
  q : Body
  pp : Irreducible p
  qp : q≠.x
  replays : substituteArrow p q=n
  decrease : ∃ t, splice q (.app t)=n
  least : ∀ r, CandidateFactor r n → PrefixLE p r

/-- Both output bodies are computed, not extracted from a Prop existential. -/
def proofBodyPrimePeel (n : Body) (hn : n≠.x) (hu : n≠unit) :
    ProofBodyPrimePeel n := by
  let p := leastNonunitFactor n hn hu
  let q := proofBodyQuotient p.prime n
  have replays : substituteArrow p.prime q=n := proofBodyQuotient_spec p.irreducible.1 p.factor
  have qp : q≠.x := by
    intro h
    rw [h,mul_zero_right] at replays
    exact hn replays.symm
  exact ⟨p.prime,q,p.irreducible,qp,replays,
    nonunit_scale_strict_suffix p.irreducible.1 p.irreducible.2.1 qp replays,p.least⟩

def playPrimeTape : List Body → Body
  | [] => unit
  | p::ps => substituteArrow p (playPrimeTape ps)

theorem tape_member_divides {p : Body} {ps : List Body} (h : p∈ps) :
    FactorsInto p (playPrimeTape ps) := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    cases h with
    | head => exact ⟨playPrimeTape qs,rfl⟩
    | tail _ e => exact factors_trans (ih e) ⟨q,scale_comm _ _⟩

def PrefixSortedTape : List Body → Prop
  | [] => True
  | p::ps => (∀ r, r∈ps → PrefixLE p r) ∧ PrefixSortedTape ps

structure ProofBodyFactorization (n : Body) where
  factors : List Body
  replays : playPrimeTape factors=n
  allPrime : ∀ p, p∈factors → Irreducible p
  sorted : PrefixSortedTape factors

/-- Fuel is a containing constructor prefix, not a natural number or
    a well-foundedness assumption on some external arithmetic. -/
private def factorByPrefix :
    (fuel n : Body) → PrefixLE n fuel → n≠.x → ProofBodyFactorization n
  | .x, _, hf, hn => False.elim (hn (prefix_zero_only hf))
  | .app fuel, n, hf, hn =>
    match bodyEq n unit with
    | isTrue e => ⟨[], e.symm, (fun _ h => by cases h), True.intro⟩
    | isFalse hu => by
      let step := proofBodyPrimePeel n hn hu
      let rest := factorByPrefix fuel step.q
        (strict_suffix_shortens_fuel step.decrease hf) step.qp
      refine ⟨step.p::rest.factors,?_,?_,⟨?_,rest.sorted⟩⟩
      · change substituteArrow step.p (playPrimeTape rest.factors)=n
        rw [rest.replays]
        exact step.replays
      · intro p h
        cases h with
        | head => exact step.pp
        | tail _ e => exact rest.allPrime p e
      · intro r h
        have hr := rest.allPrime r h
        have hd := tape_member_divides h
        rw [rest.replays] at hd
        exact step.least r ⟨hr.1,hr.2.1,factors_trans hd ⟨step.p,(scale_comm _ _).trans step.replays⟩⟩

/-- A total, executable factorization for every nonzero proof body. -/
def factorProofBody (n : Body) (hn : n≠.x) : ProofBodyFactorization n :=
  factorByPrefix n n (prefix_refl n) hn

theorem proof_body_factorization (n : Body) (hn : n≠.x) :
    ∃ ps : List Body, playPrimeTape ps=n ∧
    (∀ p, p∈ps → Irreducible p) ∧ PrefixSortedTape ps := by
  let cert := factorProofBody n hn
  exact ⟨cert.factors,cert.replays,cert.allPrime,cert.sorted⟩

theorem computed_twelve_tape :
    (factorProofBody (substituteArrow double (substituteArrow double (.app double)))
      (by intro h; cases h)).factors = [double,double,.app double] := rfl

#print axioms computed_twelve_tape
#print axioms proofBodyQuotient_spec
#print axioms proofBodyPrimePeel
#print axioms strict_suffix_shortens_fuel
#print axioms factorProofBody
#print axioms proof_body_factorization
end FreeProofAction

namespace FreeProofAction

theorem splice_reflect_x {a b : Body} (h : splice a b = a) : b=.x := by
  cases b with
  | x => rfl
  | app b => exact False.elim (no_proper_append a b h)

theorem scale_cancel_positive {u v m : Body} (hm : m≠.x)
    (h : substituteArrow u m = substituteArrow v m) : u=v := by
  have noGrowth : ∀ a b d : Body, splice a (.app d) = b →
      substituteArrow a m = substituteArrow b m → False := by
    intro a b d hab hs
    rw [←hab,scale_splice] at hs
    exact applied_product_ne_x d m hm (splice_reflect_x hs.symm)
  rcases cut_compare u v with ⟨w,hw⟩ | ⟨w,hw⟩
  · have hs := (cut_iff_splice u v w).mp hw
    cases w with
    | x => exact (splice_zero_right u).symm.trans hs
    | app w => exact False.elim (noGrowth u v w hs h)
  · have hs := (cut_iff_splice v u w).mp hw
    cases w with
    | x => exact hs.symm.trans (splice_zero_right v)
    | app w => exact False.elim (noGrowth v u w hs h.symm)

theorem signed_eq_refl (p n : Body) : SignedEq p n p n := rfl
theorem signed_eq_symm {p n a b : Body} (h : SignedEq p n a b) : SignedEq a b p n :=
  h.symm

theorem signed_eq_trans {p n a b c d : Body}
    (h : SignedEq p n a b) (k : SignedEq a b c d) : SignedEq p n c d := by
  unfold SignedEq at *
  apply suffix_unique (u := b) rfl
  symm
  calc
    splice b (splice p d) = splice (splice p b) d := by
      rw [←splice_assoc b p d,splice_comm b p]
    _ = splice (splice a n) d := by rw [h]
    _ = splice n (splice a d) := by rw [splice_comm a n,splice_assoc]
    _ = splice n (splice c b) := by rw [k]
    _ = splice b (splice c n) := by
      rw [←splice_assoc n c b,splice_comm (splice n c) b,splice_comm n c]

inductive Polar
  | zero
  | forward (t : Body)
  | backward (t : Body)

def terms : Polar → Body × Body
  | .zero => (.x,.x)
  | .forward t => (.app t,.x)
  | .backward t => (.x,.app t)

def normal : Body → Body → Polar
  | .x, .x => .zero
  | .app p, .x => .forward p
  | .x, .app n => .backward n
  | .app p, .app n => normal p n

def PolarEq (s t : Polar) : Prop :=
  SignedEq (terms s).1 (terms s).2 (terms t).1 (terms t).2

theorem normal_sound (p n : Body) :
    SignedEq p n (terms (normal p n)).1 (terms (normal p n)).2 := by
  induction p generalizing n with
  | x => cases n <;> rfl
  | app p ih =>
    cases n with
    | x => rfl
    | app n =>
      unfold SignedEq at *
      change Body.app (splice p (terms (normal p n)).2) =
        splice (terms (normal p n)).1 (.app n)
      rw [splice_right_app]
      exact congrArg Body.app (ih n)

theorem polar_eq_unique {s t : Polar} (h : PolarEq s t) : s=t := by
  cases s with
  | zero =>
    cases t with
    | zero => rfl
    | forward t =>
      change Body.x = Body.app (splice t .x) at h
      cases h
    | backward t =>
      change Body.app t = Body.x at h
      cases h
  | forward s =>
    cases t with
    | zero =>
      change Body.app (splice s .x) = Body.x at h
      cases h
    | forward t =>
      change splice (.app s) .x = splice (.app t) .x at h
      rw [splice_zero_right,splice_zero_right] at h
      exact congrArg Polar.forward (Body.app.inj h)
    | backward t =>
      change Body.app (splice s (.app t)) = Body.x at h
      cases h
  | backward s =>
    cases t with
    | zero =>
      change Body.x = Body.app s at h
      cases h
    | forward t =>
      change Body.x = Body.app (splice t (.app s)) at h
      cases h
    | backward t =>
      change Body.app t = Body.app s at h
      exact congrArg Polar.backward (Body.app.inj h.symm)

theorem normal_eq_iff_signed_eq (p n a b : Body) :
    normal p n = normal a b ↔ SignedEq p n a b := by
  constructor
  · intro h
    have hn := normal_sound p n
    rw [h] at hn
    exact signed_eq_trans hn (signed_eq_symm (normal_sound a b))
  · intro h
    exact polar_eq_unique
      (signed_eq_trans (signed_eq_symm (normal_sound p n))
        (signed_eq_trans h (normal_sound a b)))

/-- Nonnegative fraction equality as an exact relation on raw pairs.
No quotient object or ordinary natural number is assumed. -/
structure DenotedPair where
  numerator : Body
  denominator : Body
  positive : denominator≠.x

def CrossEq (a b : DenotedPair) : Prop :=
  substituteArrow a.numerator b.denominator = substituteArrow b.numerator a.denominator

theorem cross_refl (a : DenotedPair) : CrossEq a a := rfl

theorem cross_symm {a b : DenotedPair} (h : CrossEq a b) : CrossEq b a := h.symm

theorem scale_swap_last (x y z : Body) :
    substituteArrow (substituteArrow x y) z =
      substituteArrow (substituteArrow x z) y := by
  rw [substitute_assoc x y z,substitute_assoc x z y,scale_comm y z]

theorem cross_trans {a b c : DenotedPair} (h : CrossEq a b) (k : CrossEq b c) :
    CrossEq a c := by
  unfold CrossEq at *
  apply scale_cancel_positive (m := b.denominator) b.positive
  calc
    substituteArrow (substituteArrow a.numerator c.denominator) b.denominator =
      substituteArrow (substituteArrow a.numerator b.denominator) c.denominator := scale_swap_last ..
    _ = substituteArrow (substituteArrow b.numerator a.denominator) c.denominator := by rw [h]
    _ = substituteArrow (substituteArrow b.numerator c.denominator) a.denominator := scale_swap_last ..
    _ = substituteArrow (substituteArrow c.numerator b.denominator) a.denominator := by rw [k]
    _ = substituteArrow (substituteArrow c.numerator a.denominator) b.denominator := scale_swap_last ..

theorem signed_eq_scale (m : Body) {p n a b : Body} (h : SignedEq p n a b) :
    SignedEq (substituteArrow p m) (substituteArrow n m)
      (substituteArrow a m) (substituteArrow b m) := by
  unfold SignedEq at *
  rw [←scale_splice,←scale_splice,h]

theorem signed_eq_reflect_scale {m p n a b : Body} (hm : m≠.x)
    (h : SignedEq (substituteArrow p m) (substituteArrow n m)
      (substituteArrow a m) (substituteArrow b m)) : SignedEq p n a b := by
  unfold SignedEq at *
  rw [←scale_splice,←scale_splice] at h
  exact scale_cancel_positive hm h

structure SignedDenotedPair where
  forward : Body
  backward : Body
  denominator : Body
  positive : denominator≠.x

def SignedCrossEq (a b : SignedDenotedPair) : Prop :=
  SignedEq (substituteArrow a.forward b.denominator)
    (substituteArrow a.backward b.denominator)
    (substituteArrow b.forward a.denominator)
    (substituteArrow b.backward a.denominator)

theorem signed_cross_refl (a : SignedDenotedPair) : SignedCrossEq a a := rfl

theorem signed_cross_symm {a b : SignedDenotedPair} (h : SignedCrossEq a b) :
    SignedCrossEq b a := signed_eq_symm h

theorem signed_cross_trans {a b c : SignedDenotedPair}
    (h : SignedCrossEq a b) (k : SignedCrossEq b c) : SignedCrossEq a c := by
  unfold SignedCrossEq at *
  apply signed_eq_reflect_scale (m := b.denominator) b.positive
  have h' := signed_eq_scale c.denominator h
  have k' := signed_eq_scale a.denominator k
  rw [scale_swap_last a.forward b.denominator c.denominator,
      scale_swap_last a.backward b.denominator c.denominator] at h'
  rw [scale_swap_last b.forward c.denominator a.denominator,
      scale_swap_last b.backward c.denominator a.denominator,
      scale_swap_last c.forward b.denominator a.denominator,
      scale_swap_last c.backward b.denominator a.denominator] at k'
  exact signed_eq_trans h' k'

#print axioms signed_eq_scale
#print axioms signed_eq_reflect_scale
#print axioms signed_cross_trans
#print axioms scale_cancel_positive
#print axioms signed_eq_trans
#print axioms normal_sound
#print axioms polar_eq_unique
#print axioms normal_eq_iff_signed_eq
#print axioms cross_trans

end FreeProofAction


namespace FreeProofAction

theorem prime_tape_member {p : Body} {ts : List Body} (hp : Irreducible p)
    (all : ∀ q, q∈ts → Irreducible q) (h : FactorsInto p (playPrimeTape ts)) : p∈ts := by
  induction ts with
  | nil =>
    obtain ⟨w,hw⟩ := h
    exact False.elim (hp.2.1 (product_unit_left_body hw))
  | cons q ts ih =>
    have hq := all q (.head _)
    rcases irreducible_dvd_mul hp h with h1 | h2
    · rcases hq.2.2 p h1 with bad | equal
      · exact False.elim (hp.2.1 bad)
      · cases equal
        exact .head _
    · exact .tail _ (ih (fun t ht => all t (.tail _ ht)) h2)

theorem pull_prime_tape {p : Body} {ts : List Body} (h : p∈ts) :
    ∃ rest, ts.Perm (p::rest) := by
  induction h with
  | head ts => exact ⟨ts,List.Perm.refl _⟩
  | tail q h ih =>
    obtain ⟨rest,hp⟩ := ih
    exact ⟨q::rest,(hp.cons q).trans (List.Perm.swap p q rest)⟩

theorem play_permutation {a b : List Body} (h : a.Perm b) :
    playPrimeTape a=playPrimeTape b := by
  induction h with
  | nil => rfl
  | cons p _ ih => exact congrArg (substituteArrow p) ih
  | swap x y l =>
    change substituteArrow y (substituteArrow x (playPrimeTape l)) =
      substituteArrow x (substituteArrow y (playPrimeTape l))
    rw [←substitute_assoc,scale_comm y x,substitute_assoc]
  | trans _ _ h k => exact h.trans k

theorem perm_mem_direct {p : Body} {a b : List Body} (h : a.Perm b)
    (m : p∈a) : p∈b := by
  induction h with
  | nil => cases m
  | cons q _ ih =>
    cases m with
    | head => exact .head _
    | tail _ hm => exact .tail _ (ih hm)
  | swap x y l =>
    cases m with
    | head => exact .tail _ (.head _)
    | tail _ hm =>
      cases hm with
      | head => exact .head _
      | tail _ ht => exact .tail _ (.tail _ ht)
  | trans _ _ hi hj => exact hj (hi m)

theorem prime_tape_unique {a b : List Body} (pa : ∀ p, p∈a → Irreducible p)
    (pb : ∀ p, p∈b → Irreducible p) (h : playPrimeTape a=playPrimeTape b) :
    a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons p b =>
      have hp := pb p (.head _)
      exact False.elim (hp.2.1 (product_unit_left_body h.symm))
  | cons p a ih =>
    have hp := pa p (.head _)
    have hd : FactorsInto p (playPrimeTape b) := ⟨playPrimeTape a,h⟩
    obtain ⟨rest,hr⟩ := pull_prime_tape (prime_tape_member hp pb hd)
    have he := h.trans (play_permutation hr)
    change substituteArrow p (playPrimeTape a)=substituteArrow p (playPrimeTape rest) at he
    rw [scale_comm p (playPrimeTape a),scale_comm p (playPrimeTape rest)] at he
    have ce := scale_cancel_positive hp.1 he
    have pp := ih (fun q hq => pa q (.tail _ hq))
      (fun q hq => pb q (perm_mem_direct hr.symm (.tail _ hq))) ce
    exact (pp.cons p).trans hr.symm

theorem factorProofBody_universal (n : Body) (hn : n≠.x) (ts : List Body)
    (all : ∀ p, p∈ts → Irreducible p) (valid : playPrimeTape ts=n) :
    (factorProofBody n hn).factors.Perm ts :=
  prime_tape_unique (factorProofBody n hn).allPrime all
    ((factorProofBody n hn).replays.trans valid.symm)

#print axioms prime_tape_member
#print axioms play_permutation
#print axioms prime_tape_unique
#print axioms factorProofBody_universal
end FreeProofAction

namespace FreeProofAction

/-- In a prefix-sorted tape the visible first body is below each entry. -/
theorem sorted_head_prefix {p r : Body} {ts : List Body}
    (h : PrefixSortedTape (p::ts)) (hr : r∈p::ts) : PrefixLE p r := by
  cases hr with
  | head => exact prefix_refl _
  | tail _ m => exact h.1 _ m

/-- Sorted factorization uniqueness on actual proof bodies. Permutation
    existence is not needed: comparison determines both heads directly. -/
theorem sorted_prime_tape_replay_eq {a b : List Body}
    (pa : ∀ p, p∈a → Irreducible p) (pb : ∀ p, p∈b → Irreducible p)
    (sa : PrefixSortedTape a) (sb : PrefixSortedTape b)
    (h : playPrimeTape a=playPrimeTape b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons q b =>
      exact False.elim ((pb q (.head _)).2.1 (product_unit_left_body h.symm))
  | cons p a ih =>
    have hp : Irreducible p := pa p (.head _)
    cases b with
    | nil => exact False.elim (hp.2.1 (product_unit_left_body h))
    | cons q b =>
      have hq : Irreducible q := pb q (.head _)
      have mp : p∈q::b := prime_tape_member hp pb ⟨playPrimeTape a,h⟩
      have mq : q∈p::a := prime_tape_member hq pa ⟨playPrimeTape b,h.symm⟩
      have eq : p=q := prefix_antisymm (sorted_head_prefix sa mq) (sorted_head_prefix sb mp)
      cases eq
      change substituteArrow p (playPrimeTape a)=substituteArrow p (playPrimeTape b) at h
      rw [scale_comm p (playPrimeTape a),scale_comm p (playPrimeTape b)] at h
      exact congrArg (List.cons p) (ih
        (fun r hr => pa r (.tail _ hr)) (fun r hr => pb r (.tail _ hr))
        sa.2 sb.2 (scale_cancel_positive hp.1 h))

theorem sorted_prime_tapes_perm_eq {a b : List Body}
    (pa : ∀ p, p∈a → Irreducible p) (pb : ∀ p, p∈b → Irreducible p)
    (sa : PrefixSortedTape a) (sb : PrefixSortedTape b) (perm : a.Perm b) :
    a=b :=
  sorted_prime_tape_replay_eq pa pb sa sb (play_permutation perm)

theorem factorProofBody_sorted_universal (n : Body) (hn : n≠.x) (ts : List Body)
    (all : ∀ p, p∈ts → Irreducible p) (sorted : PrefixSortedTape ts)
    (valid : playPrimeTape ts=n) :
    (factorProofBody n hn).factors=ts := by
  let c := factorProofBody n hn
  exact sorted_prime_tape_replay_eq c.allPrime all c.sorted sorted (c.replays.trans valid.symm)

theorem proofBodyFactorization_eq {n : Body}
    (a b : ProofBodyFactorization n) : a=b := by
  have eq := sorted_prime_tape_replay_eq a.allPrime b.allPrime a.sorted b.sorted
    (a.replays.trans b.replays.symm)
  cases a with
  | mk a ea pa sa =>
    cases b with
    | mk b eb pb sb =>
      change a=b at eq
      cases eq
      rfl

theorem factorProofBody_certificate_canonical (n : Body) (hn : n≠.x)
    (certificate : ProofBodyFactorization n) :
    factorProofBody n hn=certificate :=
  proofBodyFactorization_eq _ _

#print axioms sorted_head_prefix
#print axioms sorted_prime_tape_replay_eq
#print axioms sorted_prime_tapes_perm_eq
#print axioms factorProofBody_sorted_universal
#print axioms proofBodyFactorization_eq
#print axioms factorProofBody_certificate_canonical
end FreeProofAction

namespace FreeProofAction

theorem factors_refl_body (a : Body) : FactorsInto a a :=
  ⟨unit,mul_unit_right a⟩

theorem factors_antisymm_body {a b : Body}
    (h : FactorsInto a b) (k : FactorsInto b a) : a=b := by
  cases a with
  | x =>
    obtain ⟨w,hw⟩ := h
    exact hw
  | app a =>
    cases b with
    | x =>
      obtain ⟨w,hw⟩ := k
      exact hw.symm
    | app b =>
      exact prefix_antisymm (factor_prefix_of_nonzero h (fun hh => by cases hh))
        (factor_prefix_of_nonzero k (fun hh => by cases hh))

def bodyGCD : Body → Body → Body
  | .x,b => b
  | .app a,b => (euclidBodyData (.app a) b (fun h => by cases h)).g

theorem bodyGCD_dvd_left (a b : Body) : FactorsInto (bodyGCD a b) a := by
  cases a with
  | x => exact factor_zero_body b
  | app a => exact (euclidBodyData (.app a) b (fun h => by cases h)).left

theorem bodyGCD_dvd_right (a b : Body) : FactorsInto (bodyGCD a b) b := by
  cases a with
  | x => exact factors_refl_body b
  | app a => exact (euclidBodyData (.app a) b (fun h => by cases h)).right

theorem bodyGCD_ne_zero_left {a b : Body} (ha : a≠.x) : bodyGCD a b≠.x := by
  cases a with
  | x => exact False.elim (ha rfl)
  | app a => exact (euclidBodyData (.app a) b (fun h => by cases h)).positive

theorem bodyGCD_transport (a b m w : Body)
    (ha : FactorsInto m (substituteArrow a w))
    (hb : FactorsInto m (substituteArrow b w)) :
    FactorsInto m (substituteArrow (bodyGCD a b) w) := by
  cases a with
  | x => exact hb
  | app a =>
    exact (euclidBodyData (.app a) b (fun h => by cases h)).transport m w ha hb

theorem bodyGCD_dvd_iff (a b m : Body) :
    FactorsInto m (bodyGCD a b) ↔ FactorsInto m a ∧ FactorsInto m b := by
  constructor
  · intro hm
    exact ⟨factors_trans hm (bodyGCD_dvd_left a b),
      factors_trans hm (bodyGCD_dvd_right a b)⟩
  · rintro ⟨ha,hb⟩
    have hm := bodyGCD_transport a b m unit
      (by rwa [mul_unit_right]) (by rwa [mul_unit_right])
    rwa [mul_unit_right] at hm

def bodyLCM (a b : Body) : Body :=
  substituteArrow a (proofBodyQuotient (bodyGCD a b) b)

theorem bodyLCM_mul_left_comm {a b : Body} (ha : a≠.x) :
    bodyLCM a b = substituteArrow b (proofBodyQuotient (bodyGCD a b) a) := by
  let g := bodyGCD a b
  let u := proofBodyQuotient g a
  let v := proofBodyQuotient g b
  have hg := bodyGCD_ne_zero_left (b:=b) ha
  have hu : substituteArrow g u=a := proofBodyQuotient_spec hg (bodyGCD_dvd_left a b)
  have hv : substituteArrow g v=b := proofBodyQuotient_spec hg (bodyGCD_dvd_right a b)
  change substituteArrow a v=substituteArrow b u
  rw [←hu,←hv,substitute_assoc,substitute_assoc,scale_comm u v]

theorem bodyLCM_dvd_iff (a b n : Body) :
    FactorsInto (bodyLCM a b) n ↔ FactorsInto a n ∧ FactorsInto b n := by
  constructor
  · intro h
    have ha : FactorsInto a (bodyLCM a b) := ⟨_,rfl⟩
    have hb : FactorsInto b (bodyLCM a b) := by
      cases a with
      | x => exact factor_zero_body b
      | app a => exact ⟨_,(bodyLCM_mul_left_comm (b:=b) (fun hn => by cases hn)).symm⟩
    exact ⟨factors_trans ha h,factors_trans hb h⟩
  · rintro ⟨⟨k,hk⟩,hB⟩
    cases a with
    | x => exact hk ▸ factor_zero_body .x
    | app a =>
      let g := bodyGCD (.app a) b
      let v := proofBodyQuotient g b
      have hg : g≠.x := bodyGCD_ne_zero_left (b:=b) (a:=.app a) (fun hh => by cases hh)
      have hv : substituteArrow g v=b := proofBodyQuotient_spec hg (bodyGCD_dvd_right (.app a) b)
      have hCa : FactorsInto b (substituteArrow (.app a) k) :=
        Eq.mp (congrArg (FactorsInto b) hk.symm) hB
      obtain ⟨z,hz⟩ := bodyGCD_transport (.app a) b b k hCa ⟨k,rfl⟩
      change substituteArrow b z=substituteArrow g k at hz
      rw [←hv,substitute_assoc,scale_comm g (substituteArrow v z),scale_comm g k] at hz
      have hV : substituteArrow v z=k := scale_cancel_positive hg hz
      refine ⟨z,?_⟩
      change substituteArrow (substituteArrow (.app a) v) z=n
      rw [substitute_assoc,hV,hk]

theorem bodyGCD_bodyLCM_product (a b : Body) :
    substituteArrow (bodyGCD a b) (bodyLCM a b)=substituteArrow a b := by
  cases a with
  | x =>
    change substituteArrow b .x=.x
    exact mul_zero_right b
  | app a =>
    let g := bodyGCD (.app a) b
    let v := proofBodyQuotient g b
    have hg : g≠.x := bodyGCD_ne_zero_left (b:=b) (a:=.app a) (fun hh => by cases hh)
    have hv : substituteArrow g v=b := proofBodyQuotient_spec hg (bodyGCD_dvd_right (.app a) b)
    change substituteArrow g (substituteArrow (.app a) v)=substituteArrow (.app a) b
    rw [←substitute_assoc,scale_comm g (.app a),substitute_assoc,hv]

theorem factors_targets_ext_body {a b : Body}
    (h : ∀ m, FactorsInto m a ↔ FactorsInto m b) : a=b :=
  factors_antisymm_body ((h a).mp (factors_refl_body a))
    ((h b).mpr (factors_refl_body b))

theorem factors_sources_ext_body {a b : Body}
    (h : ∀ m, FactorsInto a m ↔ FactorsInto b m) : a=b :=
  factors_antisymm_body ((h b).mpr (factors_refl_body b))
    ((h a).mp (factors_refl_body a))

theorem bodyGCD_comm (a b : Body) : bodyGCD a b=bodyGCD b a := by
  apply factors_targets_ext_body
  intro m
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := (bodyGCD_dvd_iff a b m).mp h
    exact (bodyGCD_dvd_iff b a m).mpr ⟨hb,ha⟩
  · intro h
    obtain ⟨hb,ha⟩ := (bodyGCD_dvd_iff b a m).mp h
    exact (bodyGCD_dvd_iff a b m).mpr ⟨ha,hb⟩

theorem bodyLCM_comm (a b : Body) : bodyLCM a b=bodyLCM b a := by
  apply factors_sources_ext_body
  intro m
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := (bodyLCM_dvd_iff a b m).mp h
    exact (bodyLCM_dvd_iff b a m).mpr ⟨hb,ha⟩
  · intro h
    obtain ⟨hb,ha⟩ := (bodyLCM_dvd_iff b a m).mp h
    exact (bodyLCM_dvd_iff a b m).mpr ⟨ha,hb⟩

theorem bodyGCD_assoc (a b c : Body) :
    bodyGCD (bodyGCD a b) c=bodyGCD a (bodyGCD b c) := by
  apply factors_targets_ext_body
  intro m
  constructor
  · intro h
    obtain ⟨hab,hc⟩ := (bodyGCD_dvd_iff (bodyGCD a b) c m).mp h
    obtain ⟨ha,hb⟩ := (bodyGCD_dvd_iff a b m).mp hab
    exact (bodyGCD_dvd_iff a (bodyGCD b c) m).mpr
      ⟨ha,(bodyGCD_dvd_iff b c m).mpr ⟨hb,hc⟩⟩
  · intro h
    obtain ⟨ha,hbc⟩ := (bodyGCD_dvd_iff a (bodyGCD b c) m).mp h
    obtain ⟨hb,hc⟩ := (bodyGCD_dvd_iff b c m).mp hbc
    exact (bodyGCD_dvd_iff (bodyGCD a b) c m).mpr
      ⟨(bodyGCD_dvd_iff a b m).mpr ⟨ha,hb⟩,hc⟩

theorem bodyLCM_assoc (a b c : Body) :
    bodyLCM (bodyLCM a b) c=bodyLCM a (bodyLCM b c) := by
  apply factors_sources_ext_body
  intro m
  constructor
  · intro h
    obtain ⟨hab,hc⟩ := (bodyLCM_dvd_iff (bodyLCM a b) c m).mp h
    obtain ⟨ha,hb⟩ := (bodyLCM_dvd_iff a b m).mp hab
    exact (bodyLCM_dvd_iff a (bodyLCM b c) m).mpr
      ⟨ha,(bodyLCM_dvd_iff b c m).mpr ⟨hb,hc⟩⟩
  · intro h
    obtain ⟨ha,hbc⟩ := (bodyLCM_dvd_iff a (bodyLCM b c) m).mp h
    obtain ⟨hb,hc⟩ := (bodyLCM_dvd_iff b c m).mp hbc
    exact (bodyLCM_dvd_iff (bodyLCM a b) c m).mpr
      ⟨(bodyLCM_dvd_iff a b m).mpr ⟨ha,hb⟩,hc⟩

theorem bodyGCD_idempotent (a : Body) : bodyGCD a a=a :=
  factors_antisymm_body (bodyGCD_dvd_left a a)
    ((bodyGCD_dvd_iff a a a).mpr ⟨factors_refl_body a,factors_refl_body a⟩)

theorem bodyLCM_idempotent (a : Body) : bodyLCM a a=a :=
  factors_antisymm_body ((bodyLCM_dvd_iff a a a).mpr ⟨factors_refl_body a,factors_refl_body a⟩)
    ⟨_,rfl⟩

theorem bodyGCD_absorb (a b : Body) : bodyGCD a (bodyLCM a b)=a :=
  factors_antisymm_body (bodyGCD_dvd_left a _)
    ((bodyGCD_dvd_iff a (bodyLCM a b) a).mpr ⟨factors_refl_body a,⟨_,rfl⟩⟩)

theorem bodyLCM_absorb (a b : Body) : bodyLCM a (bodyGCD a b)=a :=
  factors_antisymm_body ((bodyLCM_dvd_iff a (bodyGCD a b) a).mpr
    ⟨factors_refl_body a,bodyGCD_dvd_left a b⟩) ⟨_,rfl⟩

def latticeSampleFour : Body := substituteArrow double double
def latticeSampleSix : Body := substituteArrow double (.app double)
def latticeSampleTwelve : Body := substituteArrow double latticeSampleSix

theorem bodyGCD_sample_four_six : bodyGCD latticeSampleFour latticeSampleSix=double := rfl
theorem bodyLCM_sample_four_six : bodyLCM latticeSampleFour latticeSampleSix=latticeSampleTwelve := rfl

#print axioms bodyGCD_dvd_iff
#print axioms bodyLCM_dvd_iff
#print axioms bodyGCD_bodyLCM_product
#print axioms bodyGCD_comm
#print axioms bodyLCM_comm
#print axioms bodyGCD_assoc
#print axioms bodyLCM_assoc
#print axioms bodyGCD_idempotent
#print axioms bodyLCM_idempotent
#print axioms bodyGCD_absorb
#print axioms bodyLCM_absorb
#print axioms bodyGCD_sample_four_six
#print axioms bodyLCM_sample_four_six
end FreeProofAction

namespace FreeProofAction

theorem unit_factor_body (n : Body) : FactorsInto unit n :=
  ⟨n,splice_zero_right n⟩

/-- The least common multiple of all nonzero constructor prefixes. -/
def bodyPrefixLCM : Body → Body
  | .x => unit
  | .app b => bodyLCM (bodyPrefixLCM b) (.app b)

theorem bodyPrefixLCM_spec (b n : Body) :
    FactorsInto (bodyPrefixLCM b) n ↔
      ∀ u, u≠.x → PrefixLE u b → FactorsInto u n := by
  induction b with
  | x =>
    constructor
    · intro _ u hu h
      exact False.elim (hu (prefix_zero_only h))
    · intro _
      exact unit_factor_body n
  | app b ih =>
    constructor
    · intro H u hu h
      obtain ⟨old,new⟩ := (bodyLCM_dvd_iff (bodyPrefixLCM b) (.app b) n).mp H
      obtain ⟨w,hw⟩ := h
      cases w with
      | x =>
        have he : u=.app b := (splice_zero_right u).symm.trans hw
        exact he.symm ▸ new
      | app w =>
        rw [splice_right_app] at hw
        exact ih.mp old u hu ⟨w,Body.app.inj hw⟩
    · intro H
      have old : FactorsInto (bodyPrefixLCM b) n :=
        ih.mpr (fun u hu h => H u hu (prefix_app_right h))
      have new : FactorsInto (.app b) n :=
        H (.app b) (fun h => by cases h) (prefix_refl _)
      exact (bodyLCM_dvd_iff (bodyPrefixLCM b) (.app b) n).mpr ⟨old,new⟩

theorem bodyPrefixLCM_covers {b u : Body} (hu : u≠.x) (h : PrefixLE u b) :
    FactorsInto u (bodyPrefixLCM b) :=
  (bodyPrefixLCM_spec b (bodyPrefixLCM b)).mp (factors_refl_body _) u hu h

theorem bodyPrefixLCM_monotone {a b : Body} (h : PrefixLE a b) :
    FactorsInto (bodyPrefixLCM a) (bodyPrefixLCM b) :=
  (bodyPrefixLCM_spec a (bodyPrefixLCM b)).mpr
    (fun u hu huA => bodyPrefixLCM_covers hu (prefix_trans_body huA h))

theorem bodyLCM_positive {a b : Body} (ha : a≠.x) (hb : b≠.x) :
    bodyLCM a b≠.x := by
  intro hz
  have H := bodyGCD_bodyLCM_product a b
  rw [hz,mul_zero_right] at H
  cases a with
  | x => exact ha rfl
  | app a => exact applied_product_ne_x a b hb H.symm

theorem bodyPrefixLCM_positive (b : Body) : bodyPrefixLCM b≠.x := by
  induction b with
  | x => intro h; cases h
  | app b ih => exact bodyLCM_positive ih (fun h => by cases h)

/-- The numeric-growth analogue is exact quotient, not a reset or grant. -/
def bodyPrefixLCMJump (b : Body) : Body :=
  proofBodyQuotient (bodyGCD (bodyPrefixLCM b) (.app b)) (.app b)

theorem bodyPrefixLCM_step (b : Body) :
    substituteArrow (bodyPrefixLCM b) (bodyPrefixLCMJump b)=bodyPrefixLCM (.app b) := rfl

theorem bodyPrefixLCM_jump_times_gcd (b : Body) :
    substituteArrow (bodyGCD (bodyPrefixLCM b) (.app b)) (bodyPrefixLCMJump b)=.app b :=
  proofBodyQuotient_spec (bodyGCD_ne_zero_left (bodyPrefixLCM_positive b)) (bodyGCD_dvd_right _ _)

theorem bodyPrefixLCM_jump_quotient (b : Body) :
    proofBodyQuotient (bodyPrefixLCM b) (bodyPrefixLCM (.app b))=bodyPrefixLCMJump b := by
  have dp := bodyPrefixLCM_monotone (prefix_app_right (prefix_refl b))
  have eq := proofBodyQuotient_spec (bodyPrefixLCM_positive b) dp
  apply scale_cancel_positive (bodyPrefixLCM_positive b)
  rw [scale_comm _ (bodyPrefixLCM b),scale_comm (bodyPrefixLCMJump b) (bodyPrefixLCM b)]
  exact eq.trans (bodyPrefixLCM_step b).symm

theorem bodyPrefixLCM_plateau_iff (b : Body) :
    bodyPrefixLCM (.app b)=bodyPrefixLCM b ↔ FactorsInto (.app b) (bodyPrefixLCM b) := by
  constructor
  · intro h
    exact h ▸ bodyPrefixLCM_covers (fun t => by cases t) (prefix_refl (.app b))
  · intro h
    have dp := bodyPrefixLCM_monotone (prefix_app_right (prefix_refl b))
    have dz : FactorsInto (bodyPrefixLCM (.app b)) (bodyPrefixLCM b) :=
      (bodyLCM_dvd_iff (bodyPrefixLCM b) (.app b) (bodyPrefixLCM b)).mpr
        ⟨factors_refl_body _,h⟩
    exact factors_antisymm_body dz dp

theorem bodyPrefixLCM_jump_unit_iff (b : Body) :
    bodyPrefixLCMJump b=unit ↔ FactorsInto (.app b) (bodyPrefixLCM b) := by
  constructor
  · intro h
    apply (bodyPrefixLCM_plateau_iff b).mp
    have hh := (bodyPrefixLCM_step b).symm
    rw [h,mul_unit_right] at hh
    exact hh
  · intro h
    have hh := (bodyPrefixLCM_step b).trans ((bodyPrefixLCM_plateau_iff b).mpr h)
    apply scale_cancel_positive (bodyPrefixLCM_positive b)
    rw [scale_comm (bodyPrefixLCMJump b) (bodyPrefixLCM b)]
    exact hh.trans (splice_zero_right (bodyPrefixLCM b)).symm

theorem bodyPrefixLCM_sample_four :
    bodyPrefixLCM latticeSampleFour=latticeSampleTwelve := rfl

theorem bodyPrefixLCM_sample_jump_to_four :
    bodyPrefixLCMJump (.app double)=double := rfl

#print axioms bodyPrefixLCM_spec
#print axioms bodyPrefixLCM_monotone
#print axioms bodyPrefixLCM_step
#print axioms bodyPrefixLCM_jump_times_gcd
#print axioms bodyPrefixLCM_jump_quotient
#print axioms bodyPrefixLCM_plateau_iff
#print axioms bodyPrefixLCM_jump_unit_iff
#print axioms bodyPrefixLCM_sample_four
#print axioms bodyPrefixLCM_sample_jump_to_four
end FreeProofAction
