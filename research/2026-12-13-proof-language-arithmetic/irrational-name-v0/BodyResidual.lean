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

namespace RootResidual

def twice (x : Nat) : Nat := x+x
def quad (x : Nat) : Nat := twice (twice x)

structure State where
  a : Nat
  e : Nat

def Ready (s : State) : Prop := s.e≤twice s.a

/-- Interpret the independent certificate in the literal squared bracket.
    The scale D is not needed by the refinement program below. -/
def AtScale (D : Nat) (s : State) : Prop :=
  s.a*s.a+s.e=2*(D*D) ∧ Ready s

def bit (s : State) : Bool := decide (s.a<s.e)

def advance (s : State) : State :=
  if s.a<s.e then ⟨twice s.a+1, quad s.e-(quad s.a+1)⟩
  else ⟨twice s.a, quad s.e⟩

private theorem square_succ (a : Nat) :
    (a+1)*(a+1)=a*a+twice a+1 := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,twice]
  ac_rfl

private theorem twice_square (a : Nat) :
    twice a*twice a=quad (a*a) := by
  simp only [twice,quad,Nat.add_mul,Nat.mul_add]

private theorem center_doubles (D : Nat) :
    2*(twice D*twice D)=quad (2*(D*D)) := by
  rw [twice_square]
  simp only [quad,twice,Nat.mul_add]

private theorem quad_add (x y : Nat) : quad (x+y)=quad x+quad y := by
  unfold quad twice
  omega

private theorem middle_square (a : Nat) :
    (twice a+1)*(twice a+1)=quad (a*a)+(quad a+1) := by
  rw [square_succ,twice_square]
  unfold quad twice
  omega

theorem atScale_iff {D : Nat} {s : State} :
    AtScale D s ↔
      s.a*s.a≤2*(D*D) ∧ 2*(D*D)<(s.a+1)*(s.a+1) ∧ s.e=2*(D*D)-s.a*s.a := by
  unfold AtScale Ready twice
  rw [square_succ]
  unfold twice
  constructor
  · rintro ⟨eq,cap⟩
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨lower,upper,eq⟩
    exact ⟨by omega,by omega⟩

theorem midpoint_tie_impossible (a D : Nat) :
    (twice a+1)*(twice a+1)≠2*(twice D*twice D) := by
  rw [middle_square,center_doubles]
  unfold quad twice
  intro eq
  omega

/-- The exact decision is a comparison of saved remainder and left endpoint.
    Equality at the midpoint is arithmetically impossible. -/
theorem midpoint_guard_from_exact_error {D : Nat} {s : State}
    (eq : s.a*s.a+s.e=2*(D*D)) :
    (twice s.a+1)*(twice s.a+1)≤2*(twice D*twice D) ↔ s.a<s.e := by
  rw [middle_square,center_doubles,←eq,quad_add]
  unfold quad twice
  constructor
  · intro h
    omega
  · intro h
    omega

theorem midpoint_guard {D : Nat} {s : State} (h : AtScale D s) :
    ((twice s.a+1)*(twice s.a+1)≤2*(twice D*twice D) ↔ s.a<s.e) ∧
    (twice s.a+1)*(twice s.a+1)≠2*(twice D*twice D) :=
  ⟨midpoint_guard_from_exact_error h.1,midpoint_tie_impossible _ _⟩

theorem midpoint_guard_strict {D : Nat} {s : State} (h : AtScale D s) :
    (twice s.a+1)*(twice s.a+1)<2*(twice D*twice D) ↔ s.a<s.e := by
  have guard := midpoint_guard h
  exact ⟨fun e => guard.1.mp (Nat.le_of_lt e),
    fun e => Nat.lt_of_le_of_ne (guard.1.mpr e) guard.2⟩

theorem advance_ready {s : State} (h : Ready s) : Ready (advance s) := by
  unfold Ready twice at h
  by_cases b : s.a<s.e
  · simp only [Ready,advance,if_pos b,quad,twice]
    omega
  · simp only [Ready,advance,if_neg b,quad,twice]
    omega

theorem advance_atScale {D : Nat} {s : State} (h : AtScale D s) :
    AtScale (twice D) (advance s) := by
  refine ⟨?_,advance_ready h.2⟩
  rw [center_doubles,←h.1,quad_add]
  by_cases b : s.a<s.e
  · simp only [advance,if_pos b,middle_square]
    unfold quad twice
    omega
  · simp only [advance,if_neg b,twice_square]

theorem residual_start : AtScale 1 ⟨1,1⟩ := by
  unfold AtScale Ready twice
  decide

theorem selected_child (s : State) :
    (advance s).a=twice s.a+if bit s then 1 else 0 := by
  by_cases h : s.a<s.e <;> simp [advance,bit,h]

def ParentAmbiguity (observe : Nat → State → Nat × Nat × Nat) : Prop :=
  ∃ D E : Nat, ∃ s t : State, AtScale D s ∧ AtScale E t ∧
    observe D s=observe E t ∧ bit s≠bit t

/-- Both are genuine dyadic inputs. Equal saved remainder and equal two
    low bits of both a and D still do not determine the next bit. -/
theorem exact_remainder_and_low_bits_blind :
    ParentAmbiguity (fun D s => (s.e,s.a%4,D%4)) := by
  refine ⟨16,256,⟨22,28⟩,⟨362,28⟩,?_⟩
  unfold AtScale Ready twice bit
  decide

theorem no_low_bits_observer (g : Nat × Nat × Nat → Bool) :
    ¬∀ D s, AtScale D s → g (s.e,s.a%4,D%4)=bit s := by
  intro h
  obtain ⟨D,E,s,t,hs,ht,obs,sep⟩ := exact_remainder_and_low_bits_blind
  exact sep ((h D s hs).symm.trans ((congrArg g obs).trans (h E t ht)))

#print axioms atScale_iff
#print axioms midpoint_tie_impossible
#print axioms midpoint_guard_from_exact_error
#print axioms midpoint_guard
#print axioms midpoint_guard_strict
#print axioms advance_ready
#print axioms advance_atScale
#print axioms no_low_bits_observer
end RootResidual

namespace FreeProofAction

def rootBodyTwice (a : Body) : Body := splice a a
def rootBodyQuad (a : Body) : Body := rootBodyTwice (rootBodyTwice a)

/-- Division-free, subtraction-free root residual step. Only the
    actual prefix cut, splicing and constructor heads act on these bodies. -/
def rootResidualBodyStep (a e : Body) : Body × Body :=
  match cut (.app a) e with
  | none => (rootBodyTwice a, rootBodyQuad e)
  | some t => (.app (rootBodyTwice a), .app (.app (.app (rootBodyQuad t))))

theorem root_residual_local_rails (a e : Body) :
    (∃ t, splice (.app a) t=e ∧ rootResidualBodyStep a e=
      (.app (rootBodyTwice a), .app (.app (.app (rootBodyQuad t))))) ∨
    (PrefixLE e a ∧ rootResidualBodyStep a e=(rootBodyTwice a, rootBodyQuad e)) := by
  cases ec : cut (.app a) e with
  | some t =>
    exact Or.inl ⟨t,(cut_iff_splice (.app a) e t).mp ec,by unfold rootResidualBodyStep; rw [ec]⟩
  | none =>
    rcases prefix_next_dichotomy e a with h|⟨t,ht⟩
    · exact Or.inr ⟨h,by unfold rootResidualBodyStep; rw [ec]⟩
    · have hc := (cut_iff_splice (.app a) e t).mpr ht
      rw [ec] at hc
      cases hc

/-- Nat is used only in this independent semantic audit of the body program. -/
def rootAuditLength (a : Body) : Nat := interpret Nat.succ 0 a

private theorem audit_length_start (a : Body) (x : Nat) :
    interpret Nat.succ x a=x+rootAuditLength a := by
  induction a with
  | x => exact (Nat.add_zero _).symm
  | app a ih =>
    change Nat.succ (interpret Nat.succ x a)=x+Nat.succ (rootAuditLength a)
    rw [ih,Nat.add_succ]

private theorem audit_length_splice (a e : Body) :
    rootAuditLength (splice a e)=rootAuditLength a+rootAuditLength e := by
  unfold rootAuditLength
  rw [interpret_splice]
  exact (audit_length_start a (interpret Nat.succ 0 e)).trans (Nat.add_comm _ _)

private theorem audit_length_twice (a : Body) :
    rootAuditLength (rootBodyTwice a)=RootResidual.twice (rootAuditLength a) :=
  audit_length_splice a a

private theorem audit_length_quad (a : Body) :
    rootAuditLength (rootBodyQuad a)=RootResidual.quad (rootAuditLength a) := by
  unfold rootBodyQuad RootResidual.quad
  rw [audit_length_twice,audit_length_twice]

theorem root_residual_body_readback (a e : Body) :
    let out := rootResidualBodyStep a e
    RootResidual.State.mk (rootAuditLength out.1) (rootAuditLength out.2) =
      RootResidual.advance ⟨rootAuditLength a,rootAuditLength e⟩ := by
  dsimp only
  rcases root_residual_local_rails a e with ⟨t,ht,eq⟩|⟨⟨t,ht⟩,eq⟩
  · have et : rootAuditLength e=Nat.succ (rootAuditLength a)+rootAuditLength t := by
      rw [←ht,audit_length_splice]
      rfl
    have gt : rootAuditLength a<rootAuditLength e := by omega
    rw [eq]
    simp only [RootResidual.advance,if_pos gt]
    change RootResidual.State.mk (rootAuditLength (rootBodyTwice a)+1)
      (rootAuditLength (rootBodyQuad t)+3) = _
    rw [audit_length_twice,audit_length_quad]
    congr 1
    unfold RootResidual.quad RootResidual.twice
    omega
  · have et : rootAuditLength a=rootAuditLength e+rootAuditLength t := by
      rw [←ht,audit_length_splice]
    have le : ¬rootAuditLength a<rootAuditLength e := by omega
    rw [eq]
    simp only [RootResidual.advance,if_neg le,audit_length_twice,audit_length_quad]

#print axioms root_residual_local_rails
#print axioms root_residual_body_readback
end FreeProofAction
