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

namespace ProofFractions
open FreeProofAction
local infixl:70 " ** " => substituteArrow
local infixl:65 " ++b " => splice

structure Fraction where
  numerator : Body
  denominator : Body
  nonzero : denominator ≠ .x

def Agree (a b : Fraction) : Prop :=
  a.numerator ** b.denominator = b.numerator ** a.denominator

theorem nonzero_product {a b : Body} (ha : a ≠ .x) (hb : b ≠ .x) :
    a ** b ≠ .x := by
  cases a with
  | x => exact False.elim (ha rfl)
  | app a => exact applied_product_ne_x a b hb

def multiply (a b : Fraction) : Fraction :=
  ⟨a.numerator ** b.numerator, a.denominator ** b.denominator,
    nonzero_product a.nonzero b.nonzero⟩

def add (a b : Fraction) : Fraction :=
  ⟨(a.numerator ** b.denominator) ++b (b.numerator ** a.denominator),
    a.denominator ** b.denominator, nonzero_product a.nonzero b.nonzero⟩

theorem swap_mid (a b c : Body) : a ** b ** c = a ** c ** b := by
  rw [substitute_assoc,scale_comm b c,←substitute_assoc]

theorem shuffle (a b c d : Body) :
    (a ** b) ** (c ** d) = (a ** c) ** (b ** d) := by
  rw [←substitute_assoc,swap_mid a b c,substitute_assoc]

theorem agree_refl (a : Fraction) : Agree a a := rfl
theorem agree_symm {a b : Fraction} (h : Agree a b) : Agree b a := h.symm

/-- The only additional premise for this route to transitivity is
    cancellation of a nonzero common denominator. -/
theorem agree_trans_of_cancel
    (cancel : ∀ {a b m : Body}, m ≠ .x → a ** m = b ** m → a=b)
    {a b c : Fraction} (h : Agree a b) (k : Agree b c) : Agree a c := by
  apply cancel b.nonzero
  unfold Agree at h k
  calc
    a.numerator ** c.denominator ** b.denominator =
        a.numerator ** b.denominator ** c.denominator := swap_mid .. 
    _ = b.numerator ** a.denominator ** c.denominator := by rw [h]
    _ = b.numerator ** c.denominator ** a.denominator := swap_mid ..
    _ = c.numerator ** b.denominator ** a.denominator := by rw [k]
    _ = c.numerator ** a.denominator ** b.denominator := swap_mid ..

theorem multiply_respects {a a' b b' : Fraction}
    (h : Agree a a') (k : Agree b b') : Agree (multiply a b) (multiply a' b') := by
  unfold Agree at h k
  change (a.numerator ** b.numerator) ** (a'.denominator ** b'.denominator) =
    (a'.numerator ** b'.numerator) ** (a.denominator ** b.denominator)
  rw [shuffle a.numerator b.numerator a'.denominator b'.denominator,
      shuffle a'.numerator b'.numerator a.denominator b.denominator, h, k]

theorem align_cross (an bd ad' bd' : Body) :
    (an ** bd) ** (ad' ** bd') = (an ** ad') ** (bd ** bd') := shuffle ..

theorem splice_congr {a b c d : Body} (h : a=c) (k : b=d) :
    splice a b=splice c d := by subst c; subst d; rfl

theorem add_respects {a a' b b' : Fraction}
    (h : Agree a a') (k : Agree b b') : Agree (add a b) (add a' b') := by
  unfold Agree at h k
  change ((a.numerator ** b.denominator) ++b (b.numerator ** a.denominator)) **
      (a'.denominator ** b'.denominator) =
    ((a'.numerator ** b'.denominator) ++b (b'.numerator ** a'.denominator)) **
      (a.denominator ** b.denominator)
  rw [scale_splice,scale_splice]
  apply splice_congr
  · rw [shuffle a.numerator b.denominator a'.denominator b'.denominator,
      shuffle a'.numerator b'.denominator a.denominator b.denominator,
      h,scale_comm b.denominator b'.denominator]
  · rw [scale_comm a'.denominator b'.denominator,scale_comm a.denominator b.denominator,
      shuffle b.numerator a.denominator b'.denominator a'.denominator,
      shuffle b'.numerator a'.denominator b.denominator a.denominator,
      k,scale_comm a.denominator a'.denominator]

#print axioms agree_trans_of_cancel
#print axioms multiply_respects
#print axioms add_respects
end ProofFractions


namespace ProofFractions
theorem agree_trans {a b c : Fraction}
    (h : Agree a b) (k : Agree b c) : Agree a c :=
  agree_trans_of_cancel FreeProofAction.scale_cancel_positive h k

#print axioms agree_trans
end ProofFractions

namespace ProofBodyUnevenMesh
open FreeProofAction

local infixr:65 " +b " => splice
local infixl:70 " *b " => substituteArrow

def meshSquare (u : Body) : Body := u *b u

def meshEnd (a : Body) : List Body → Body
  | [] => a
  | h::hs => meshEnd (a +b h) hs

def meshWidth : List Body → Body
  | [] => .x
  | h::hs => h +b meshWidth hs

def meshLeftArea (a : Body) : List Body → Body
  | [] => .x
  | h::hs => (a *b h) +b meshLeftArea (a +b h) hs

def meshSquares : List Body → Body
  | [] => .x
  | h::hs => meshSquare h +b meshSquares hs

theorem mesh_mul_add (a h k : Body) :
    a *b (h +b k) = (a *b h) +b (a *b k) := by
  rw [scale_comm a (h +b k),scale_splice,scale_comm h a,scale_comm k a]

theorem mesh_double (a : Body) : double *b a = a +b a := by
  change a +b (a +b .x) = a +b a
  rw [splice_zero_right]

theorem mesh_splice_slide (a b c : Body) :
    a +b (b +b c) = b +b (a +b c) := by
  rw [←splice_assoc,splice_comm a b,splice_assoc]

theorem squareStep (a h : Body) :
    meshSquare (a +b h) = meshSquare a +b ((double *b (a *b h)) +b meshSquare h) := by
  unfold meshSquare
  rw [scale_splice,mesh_mul_add a a h,mesh_mul_add h a h,scale_comm h a,mesh_double]
  rw [splice_assoc,splice_assoc (a *b h) (a *b h) (h *b h)]

theorem meshEnd_eq_splice (a : Body) (hs : List Body) :
    meshEnd a hs = a +b meshWidth hs := by
  induction hs generalizing a with
  | nil => exact (splice_zero_right a).symm
  | cons h hs ih =>
    change meshEnd (a +b h) hs = a +b (h +b meshWidth hs)
    rw [ih,splice_assoc]

theorem meshEnd_append (a : Body) (hs ks : List Body) :
    meshEnd a (hs++ks) = meshEnd (meshEnd a hs) ks := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih => exact ih (a +b h)

theorem meshLeftArea_append (a : Body) (hs ks : List Body) :
    meshLeftArea a (hs++ks) = meshLeftArea a hs +b meshLeftArea (meshEnd a hs) ks := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih =>
    change (a *b h) +b meshLeftArea (a +b h) (hs++ks) =
      ((a *b h) +b meshLeftArea (a +b h) hs) +b meshLeftArea (meshEnd (a +b h) hs) ks
    rw [ih,splice_assoc]

theorem meshSquares_append (hs ks : List Body) :
    meshSquares (hs++ks) = meshSquares hs +b meshSquares ks := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change meshSquare h +b meshSquares (hs++ks) =
      (meshSquare h +b meshSquares hs) +b meshSquares ks
    rw [ih,splice_assoc]

theorem meshSquareTelescopes (a : Body) (hs : List Body) :
    meshSquare (meshEnd a hs) =
      meshSquare a +b ((double *b meshLeftArea a hs) +b meshSquares hs) := by
  induction hs generalizing a with
  | nil =>
    change meshSquare a = meshSquare a +b ((double *b .x) +b .x)
    rw [mul_zero_right,splice_zero_right,splice_zero_right]
  | cons h hs ih =>
    change meshSquare (meshEnd (a +b h) hs) =
      meshSquare a +b ((double *b ((a *b h) +b meshLeftArea (a +b h) hs)) +b
        (meshSquare h +b meshSquares hs))
    rw [ih,squareStep,mesh_mul_add]
    simp only [splice_assoc]
    rw [mesh_splice_slide (meshSquare h) (double *b meshLeftArea (a +b h) hs)]

theorem meshRefineStart_end (a u v : Body) (tail : List Body) :
    meshEnd a (u::v::tail) = meshEnd a ((u +b v)::tail) := by
  change meshEnd ((a +b u) +b v) tail = meshEnd (a +b (u +b v)) tail
  rw [splice_assoc]

theorem meshRefineStart_left (a u v : Body) (tail : List Body) :
    meshLeftArea a (u::v::tail) =
      meshLeftArea a ((u +b v)::tail) +b (u *b v) := by
  change (a *b u) +b (((a +b u) *b v) +b meshLeftArea ((a +b u) +b v) tail) =
    ((a *b (u +b v)) +b meshLeftArea (a +b (u +b v)) tail) +b (u *b v)
  rw [scale_splice,mesh_mul_add,splice_assoc a u v]
  simp only [splice_assoc]
  rw [splice_comm (u *b v) (meshLeftArea (a +b (u +b v)) tail)]

theorem meshRefineStart_defect (u v : Body) (tail : List Body) :
    meshSquares ((u +b v)::tail) = meshSquares (u::v::tail) +b (double *b (u *b v)) := by
  change meshSquare (u +b v) +b meshSquares tail =
    (meshSquare u +b (meshSquare v +b meshSquares tail)) +b (double *b (u *b v))
  rw [squareStep]
  simp only [splice_assoc]
  rw [splice_comm (double *b (u *b v)) (meshSquare v +b meshSquares tail),splice_assoc (meshSquare v)]

theorem meshRefineAt_end (a u v : Body) (pre tail : List Body) :
    meshEnd a (pre++u::v::tail) = meshEnd a (pre++(u +b v)::tail) := by
  rw [meshEnd_append,meshEnd_append,meshRefineStart_end]

theorem meshRefineAt_left (a u v : Body) (pre tail : List Body) :
    meshLeftArea a (pre++u::v::tail) =
      meshLeftArea a (pre++(u +b v)::tail) +b (u *b v) := by
  rw [meshLeftArea_append,meshLeftArea_append,meshRefineStart_left,splice_assoc]

theorem meshRefineAt_defect (u v : Body) (pre tail : List Body) :
    meshSquares (pre++(u +b v)::tail) =
      meshSquares (pre++u::v::tail) +b (double *b (u *b v)) := by
  rw [meshSquares_append,meshSquares_append,meshRefineStart_defect,splice_assoc]

def onScale (n d : Body) (hd : d≠.x) : ProofFractions.Fraction := ⟨n,d,hd⟩

theorem sameScale_add (m n d : Body) (hd : d≠.x) :
    ProofFractions.Agree (ProofFractions.add (onScale m d hd) (onScale n d hd))
      (onScale (m +b n) d hd) := by
  change ((m *b d) +b (n *b d)) *b d = (m +b n) *b (d *b d)
  rw [←scale_splice,substitute_assoc]

/-- Common-denominator exact identity, using cross-agreement only. -/
theorem fractionMeshTelescopes (a d : Body) (hd : d≠.x) (hs : List Body) :
    ProofFractions.Agree
      (ProofFractions.multiply (onScale (meshEnd a hs) d hd) (onScale (meshEnd a hs) d hd))
      (ProofFractions.add
        (ProofFractions.multiply (onScale a d hd) (onScale a d hd))
        (onScale ((double *b meshLeftArea a hs) +b meshSquares hs) (meshSquare d)
          (ProofFractions.nonzero_product hd hd))) := by
  let corr := (double *b meshLeftArea a hs) +b meshSquares hs
  have hd2 : meshSquare d≠.x := ProofFractions.nonzero_product hd hd
  change ProofFractions.Agree (onScale (meshSquare (meshEnd a hs)) (meshSquare d) hd2)
    (ProofFractions.add (onScale (meshSquare a) (meshSquare d) hd2) (onScale corr (meshSquare d) hd2))
  rw [meshSquareTelescopes a hs]
  exact ProofFractions.agree_symm (sameScale_add (meshSquare a) corr (meshSquare d) hd2)

#print axioms squareStep
#print axioms meshEnd_eq_splice
#print axioms meshEnd_append
#print axioms meshLeftArea_append
#print axioms meshSquares_append
#print axioms meshSquareTelescopes
#print axioms meshRefineStart_end
#print axioms meshRefineStart_left
#print axioms meshRefineStart_defect
#print axioms meshRefineAt_end
#print axioms meshRefineAt_left
#print axioms meshRefineAt_defect
#print axioms fractionMeshTelescopes
end ProofBodyUnevenMesh

namespace OddWidthArithmetic
open FreeProofAction ProofBodyUnevenMesh

def count : Body → Nat
  | .x => 0
  | .app t => count t + 1

def fromCount : Nat → Body
  | 0 => .x
  | n+1 => .app (fromCount n)

@[simp] theorem count_fromCount (n : Nat) : count (fromCount n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (·+1) ih

@[simp] theorem count_splice (u v : Body) : count (splice u v)=count u+count v := by
  induction u with
  | x => simp [splice,count]
  | app t ih =>
    simp only [splice,count,ih]
    omega

@[simp] theorem count_product (u v : Body) : count (substituteArrow u v)=count u*count v := by
  induction u with
  | x => simp [substituteArrow,count]
  | app t ih =>
    simp only [substituteArrow,count_splice,count,ih,Nat.add_mul,Nat.one_mul]
    exact Nat.add_comm _ _

@[simp] theorem count_square (u : Body) : count (meshSquare u)=count u*count u :=
  count_product u u

def oddWidths (k : Nat) : Nat → List Body
  | 0 => []
  | n+1 => fromCount (2*k+1) :: oddWidths (k+1) n

def weighted (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (k*k)*(2*k+1)+weighted (k+1) n

def oddSquares (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (2*k+1)*(2*k+1)+oddSquares (k+1) n

theorem odd_mesh_readback (n k : Nat) (a : Body) (ha : count a=k*k) :
    count (meshEnd a (oddWidths k n))=(k+n)*(k+n) ∧
    count (meshLeftArea a (oddWidths k n))=weighted k n ∧
    count (meshSquares (oddWidths k n))=oddSquares k n := by
  induction n generalizing k a with
  | zero => simpa [oddWidths,meshEnd,meshLeftArea,meshSquares,weighted,oddSquares,count] using ha
  | succ n ih =>
    let next := splice a (fromCount (2*k+1))
    have hn : count next=(k+1)*(k+1) := by
      simp only [next,count_splice,count_fromCount,ha,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    obtain ⟨he,hw,hs⟩ := ih (k+1) next hn
    refine ⟨?_,?_,?_⟩
    · have hh : k+1+n=k+(n+1) := by omega
      simpa only [oddWidths,meshEnd,hh] using he
    · change count (splice (substituteArrow a (fromCount (2*k+1)))
          (meshLeftArea next (oddWidths (k+1) n))) = _
      simp only [count_splice,count_product,count_fromCount,ha,hw,weighted]
    · change count (splice (meshSquare (fromCount (2*k+1)))
          (meshSquares (oddWidths (k+1) n))) = _
      simp only [count_splice,count_square,count_fromCount,hs,oddSquares]

theorem uneven_square_nodes_weighted (n : Nat) :
    (n*n)*(n*n)=2*weighted 0 n+oddSquares 0 n := by
  obtain ⟨he,hw,hs⟩ := odd_mesh_readback n 0 .x rfl
  have hh := congrArg count (meshSquareTelescopes .x (oddWidths 0 n))
  simpa only [count_square,count_splice,count_product,he,hw,hs,count,double,unit,
    Nat.zero_add,Nat.zero_mul] using hh

theorem odd_square_cubic_step (k : Nat) :
    3*((2*k+1)*(2*k+1)) + 4*(k*k*k)+(k+1) =
       4*((k+1)*(k+1)*(k+1))+k := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  simp only [←Nat.mul_assoc]
  omega

theorem odd_square_cubic (n k : Nat) :
    3*oddSquares k n + 4*(k*k*k) + (k+n) =
      4*((k+n)*(k+n)*(k+n)) + k := by
  induction n generalizing k with
  | zero => simp [oddSquares]
  | succ n ih =>
    have a := ih (k+1)
    have b := odd_square_cubic_step k
    have hEq : k+1+n=k+(n+1) := by omega
    rw [hEq] at a
    rw [oddSquares,Nat.mul_add 3 ((2*k+1)*(2*k+1)) (oddSquares (k+1) n)]
    omega

theorem odd_width_weighted_polynomial_sum (n : Nat) :
    6*weighted 0 n + 4*(n*n*n) = 3*((n*n)*(n*n)) + n := by
  have hS := uneven_square_nodes_weighted n
  have hO := odd_square_cubic n 0
  simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero] at hO
  omega

theorem concrete_weighted_sample : weighted 0 4=86 := rfl

end OddWidthArithmetic
#print axioms OddWidthArithmetic.uneven_square_nodes_weighted
#print axioms OddWidthArithmetic.odd_width_weighted_polynomial_sum
#print axioms OddWidthArithmetic.concrete_weighted_sample
