import BinaryFamily.Prefix

namespace ProofBodySqrtTwo
open FreeProofAction

local infixl:70 " *b " => substituteArrow
local infixr:65 " +b " => splice

def RootLT (a b : Body) : Prop := ∃ t : Body, a +b (.app t)=b

theorem rootLT_iff_succ (a b : Body) : RootLT a b ↔ PrefixLE (.app a) b := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,(splice_right_app a t).symm.trans h⟩
  · rintro ⟨t,h⟩
    exact ⟨t,(splice_right_app a t).trans h⟩

theorem root_absorb_le {a b c : Body} (ha : RootLT a b) (hb : PrefixLE b c) :
    RootLT a c :=
  (rootLT_iff_succ a c).mpr (prefix_trans_body ((rootLT_iff_succ a b).mp ha) hb)

theorem root_not_lt_self (a : Body) : ¬ RootLT a a := by
  rintro ⟨t,h⟩
  exact no_proper_append a t h

theorem root_zeroLE (b : Body) : PrefixLE .x b := zero_prefix b

def rootPrefixDecision (a b : Body) : Decidable (PrefixLE a b) :=
  match h : cut a b with
  | some t => isTrue ⟨t,(cut_iff_splice a b t).mp h⟩
  | none => isFalse (fun ⟨t,ht⟩ => Option.noConfusion (h.symm.trans ((cut_iff_splice a b t).mpr ht)))

theorem root_le_scale {a b : Body} (h : PrefixLE a b) (m : Body) :
    PrefixLE (a *b m) (b *b m) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t *b m,?_⟩
  rw [←scale_splice,ht]

theorem root_lt_scale {a b m : Body} (h : RootLT a b) (hm : m≠.x) :
    RootLT (a *b m) (b *b m) := by
  obtain ⟨t,ht⟩ := h
  match hM : (.app t) *b m with
  | .x => exact False.elim (applied_product_ne_x t m hm hM)
  | .app w =>
    refine ⟨w,?_⟩
    rw [← hM,←scale_splice,ht]

def rootSquare (a : Body) : Body := a *b a
def rootTwice (a : Body) : Body := a *b double
def rootFour : Body := double *b double
def rootTarget (d : Body) : Body := rootTwice (rootSquare d)

theorem rootSquare_mono {a b : Body} (h : PrefixLE a b) :
    PrefixLE (rootSquare a) (rootSquare b) := by
  have h1 := root_le_scale h a
  have h2 := root_le_scale h b
  rw [scale_comm b a] at h1
  exact prefix_trans_body h1 h2

theorem root_mul_swap_mid (a b c : Body) :
    (a *b b) *b c = (a *b c) *b b := by
  rw [substitute_assoc,scale_comm b c,←substitute_assoc]

theorem root_mul_shuffle (a b c d : Body) :
    (a *b b) *b (c *b d) = (a *b c) *b (b *b d) := by
  rw [←substitute_assoc,root_mul_swap_mid a b c,substitute_assoc]

theorem rootSquare_twice (a : Body) :
    rootSquare (rootTwice a)=rootSquare a *b rootFour :=
  root_mul_shuffle a double a double

theorem rootTarget_twice (d : Body) :
    rootTarget (rootTwice d)=rootTarget d *b rootFour := by
  change rootSquare (rootTwice d) *b double = (rootSquare d *b double) *b rootFour
  rw [rootSquare_twice,root_mul_swap_mid]

theorem rootTwice_app (a : Body) :
    rootTwice (.app a) = .app (.app (rootTwice a)) := rfl

theorem rootTwice_nonzero {a : Body} (h : a≠.x) : rootTwice a≠.x := by
  cases a with
  | x => exact False.elim (h rfl)
  | app a => intro hz; cases hz

theorem rootFour_nonzero : rootFour≠.x := fun h => by cases h

structure RootBracket (d : Body) where
  low : Body
  low_valid : PrefixLE (rootSquare low) (rootTarget d)
  upper_valid : RootLT (rootTarget d) (rootSquare (.app low))

structure RootStep (d : Body) (r : RootBracket d) where
  next : RootBracket (rootTwice d)
  low_nested : PrefixLE (rootTwice r.low) next.low
  high_nested : PrefixLE (.app next.low) (rootTwice (.app r.low))
  single_bit : next.low = rootTwice r.low ∨ next.low = .app (rootTwice r.low)

/-- Exactly one decidable midpoint comparison. -/
def rootDyadicStep (d : Body) (r : RootBracket d) : RootStep d r := by
  let k := rootTwice r.low
  let mid := Body.app k
  have hlo : PrefixLE (rootSquare k) (rootTarget (rootTwice d)) := by
    rw [rootTarget_twice,rootSquare_twice]
    exact root_le_scale r.low_valid rootFour
  have hup : RootLT (rootTarget (rootTwice d)) (rootSquare (.app mid)) := by
    change RootLT (rootTarget (rootTwice d)) (rootSquare (rootTwice (.app r.low)))
    rw [rootTarget_twice,rootSquare_twice]
    exact root_lt_scale r.upper_valid rootFour_nonzero
  cases rootPrefixDecision (rootSquare mid) (rootTarget (rootTwice d)) with
  | isTrue h =>
    exact ⟨⟨mid,h,hup⟩,prefix_app_right (prefix_refl k),
      prefix_refl _,Or.inr rfl⟩
  | isFalse h =>
    have hup' : RootLT (rootTarget (rootTwice d)) (rootSquare mid) := by
      exact (rootLT_iff_succ _ _).mpr
        ((prefix_next_dichotomy (rootSquare mid) (rootTarget (rootTwice d))).resolve_left h)
    exact ⟨⟨k,hlo,hup'⟩,prefix_refl k,
      prefix_app_right (prefix_refl mid),Or.inl rfl⟩

theorem rootBracket_unique (d : Body) (r s : RootBracket d) : r.low=s.low := by
  have noCross : ∀ (u v : RootBracket d), PrefixLE (.app u.low) v.low → False := by
    intro u v h
    exact root_not_lt_self _ (root_absorb_le u.upper_valid
      (prefix_trans_body (rootSquare_mono h) v.low_valid))
  rcases prefix_next_dichotomy r.low s.low with h | h
  · rcases prefix_next_dichotomy s.low r.low with k | k
    · exact prefix_antisymm h k
    · exact False.elim (noCross r s k)
  · exact False.elim (noCross s r h)

def rootBracketOne : RootBracket unit :=
  ⟨unit,⟨unit,rfl⟩,⟨unit,rfl⟩⟩

def rootDyadicDenom : Body → Body
  | .x => unit
  | .app t => rootTwice (rootDyadicDenom t)

def rootBracketAt : (depth : Body) → RootBracket (rootDyadicDenom depth)
  | .x => rootBracketOne
  | .app t => (rootDyadicStep (rootDyadicDenom t) (rootBracketAt t)).next

theorem rootDyadicDenom_pos (t : Body) : rootDyadicDenom t≠.x := by
  induction t with
  | x => intro h; cases h
  | app t ih => exact rootTwice_nonzero ih

theorem root_succ_le_twice {d : Body} (hd : d≠.x) :
    PrefixLE (.app d) (rootTwice d) := by
  cases d with
  | x => exact False.elim (hd rfl)
  | app d =>
    refine ⟨d,?_⟩
    change Body.app (Body.app (d +b d)) = Body.app (Body.app (d *b double))
    have h : d +b d = d *b double := by
      rw [scale_comm d double]
      change d +b d = d +b (d +b .x)
      rw [splice_zero_right]
    exact congrArg (fun t => Body.app (Body.app t)) h

theorem rootDenom_dominates_depth (t : Body) : PrefixLE t (rootDyadicDenom t) := by
  induction t with
  | x => exact zero_prefix unit
  | app t ih =>
    have h : PrefixLE (.app t) (.app (rootDyadicDenom t)) := by
      obtain ⟨w,hw⟩ := ih
      exact ⟨w,congrArg Body.app hw⟩
    exact prefix_trans_body h (root_succ_le_twice (rootDyadicDenom_pos t))

theorem rootDenom_unbounded (threshold : Body) :
    ∃ depth : Body, RootLT threshold (rootDyadicDenom depth) :=
  ⟨.app threshold,(rootLT_iff_succ _ _).mpr (rootDenom_dominates_depth (.app threshold))⟩

#print axioms rootPrefixDecision
#print axioms rootDyadicStep
#print axioms rootBracket_unique
#print axioms rootBracketAt
#print axioms rootDenom_unbounded
end ProofBodySqrtTwo

namespace ProofBodySqrtTwo
open FreeProofAction
local infixl:70 " *b " => substituteArrow
local infixr:65 " +b " => splice

theorem root_le_reflect_scale {a b m : Body} (hm : m≠.x)
    (h : PrefixLE (a *b m) (b *b m)) : PrefixLE a b := by
  rcases prefix_next_dichotomy a b with ha | hb
  · exact ha
  · have hlt := (rootLT_iff_succ b a).mpr hb
    exact False.elim (root_not_lt_self _ (root_absorb_le (root_lt_scale hlt hm) h))

/-- Rational weak order by multiplication across denominators only. -/
def rootCrossLE (a d b e : Body) : Prop := PrefixLE (a *b e) (b *b d)

theorem rootCrossLE_trans {a b c d e f : Body} (he : e≠.x)
    (h : rootCrossLE a d b e) (k : rootCrossLE b e c f) :
    rootCrossLE a d c f := by
  have h1 := root_le_scale h f
  have k1 := root_le_scale k d
  rw [root_mul_swap_mid a e f,root_mul_swap_mid b d f] at h1
  rw [root_mul_swap_mid c e d] at k1
  exact root_le_reflect_scale he (prefix_trans_body h1 k1)

def RootNests {d e : Body} (r : RootBracket d) (s : RootBracket e) : Prop :=
  rootCrossLE r.low d s.low e ∧ rootCrossLE (.app s.low) e (.app r.low) d

theorem rootNests_refl {d : Body} (r : RootBracket d) : RootNests r r :=
  ⟨prefix_refl _,prefix_refl _⟩

theorem rootNests_trans {d e f : Body} (he : e≠.x)
    {r : RootBracket d} {s : RootBracket e} {t : RootBracket f}
    (h : RootNests r s) (k : RootNests s t) : RootNests r t :=
  ⟨rootCrossLE_trans he h.1 k.1,rootCrossLE_trans he k.2 h.2⟩

theorem root_reorder_twice (a d : Body) :
    (rootTwice a) *b d = a *b (rootTwice d) := by
  change (a *b double) *b d = a *b (d *b double)
  rw [substitute_assoc,scale_comm double d]

theorem rootStep_cross_nests (d : Body) (r : RootBracket d) :
    RootNests r (rootDyadicStep d r).next := by
  let S := rootDyadicStep d r
  have lo := root_le_scale S.low_nested d
  have hi := root_le_scale S.high_nested d
  rw [root_reorder_twice] at lo hi
  exact ⟨lo,hi⟩

theorem rootBracketAt_nests {a b : Body} (hab : PrefixLE a b) :
    RootNests (rootBracketAt a) (rootBracketAt b) := by
  obtain ⟨t,ht⟩ := hab
  subst b
  induction t with
  | x =>
    rw [splice_zero_right]
    exact rootNests_refl _
  | app t ih =>
    rw [splice_right_app]
    exact rootNests_trans (rootDyadicDenom_pos (a +b t)) ih (rootStep_cross_nests _ _)

theorem rootIndependentCertificates_nest {a b : Body} (h : PrefixLE a b)
    (r : RootBracket (rootDyadicDenom a)) (s : RootBracket (rootDyadicDenom b)) :
    RootNests r s := by
  change rootCrossLE r.low (rootDyadicDenom a) s.low (rootDyadicDenom b) ∧
    rootCrossLE (.app s.low) (rootDyadicDenom b) (.app r.low) (rootDyadicDenom a)
  rw [rootBracket_unique _ r (rootBracketAt a),rootBracket_unique _ s (rootBracketAt b)]
  exact rootBracketAt_nests h

theorem rootBracket_numerator_width (t : Body) :
    (rootBracketAt t).low +b unit = .app (rootBracketAt t).low := by
  unfold unit
  rw [splice_right_app,splice_zero_right]

/-- In cross-multiplied order there is a bracket width 1/D below 1/T
    for every positive threshold denominator T; the existential also
    works formally at the zero coordinate, with no fractional reading there. -/
theorem rootBracket_reciprocal_width_arbitrary (threshold : Body) :
    ∃ j : Body, RootLT (unit *b threshold) (unit *b rootDyadicDenom j) := by
  obtain ⟨j,hj⟩ := rootDenom_unbounded threshold
  refine ⟨j,?_⟩
  rw [scale_comm unit threshold,scale_comm unit (rootDyadicDenom j),mul_unit_right,mul_unit_right]
  exact hj

#print axioms rootCrossLE_trans
#print axioms rootStep_cross_nests
#print axioms rootBracketAt_nests
#print axioms rootIndependentCertificates_nest
#print axioms rootBracket_numerator_width
#print axioms rootBracket_reciprocal_width_arbitrary
end ProofBodySqrtTwo
