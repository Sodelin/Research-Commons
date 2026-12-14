import SuffixCache
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/- Extended Euclid directly over proof bodies. Track the *negative*
   coefficient modulo Q. No search over possible coefficients or states. -/
namespace FreeProofAction.SuffixEuclid
open ActionPrimes VisibleSuffix SuffixLayer SuffixCache
variable {q t a b x y r d : Body} {j : Nat}

def update (q m x y : Body) : Body :=
  splice x (complement q (substituteArrow m y)).val.val

theorem step {m z : Body} (s : splice (substituteArrow m b) z=a)
    (h : Req q t x a) (g : Req q t y b) : Req q t (update q m x y) z := by
  let w := substituteArrow m y
  let c := (complement q w).val.val
  have p := factor_scale_right_body g m
  rw [scale_splice,scale_comm b,scale_swap_last,substitute_assoc] at p
  have l := factor_scale_right_body (complement q w).property t
  rw [scale_comm] at l
  apply factor_suffix_body _ p (factor_splice_body h l)
  change splice (splice (substituteArrow m b) (substituteArrow t w))
      (splice z (substituteArrow t (splice x c))) =
    splice (splice a (substituteArrow t x)) (substituteArrow t (splice c w))
  rw [splice_assoc,splice_comm (substituteArrow t w),splice_assoc z]
  rw [←splice_assoc,s,mul_splice_right_body,mul_splice_right_body]
  rw [splice_assoc a,splice_assoc]

def coeff (q : Body) : Body → Body → Body → Body → Body → Body
  | .x, _, _, x, _ => x
  | .app _, _, .x, x, _ => x
  | .app f, a, .app b, x, y =>
    coeff q f (.app b) (split b a).r y (update q (split b a).q x y)

theorem invariant (f : Body) (l : PrefixLE b f)
    (h : Req q t x a) (g : Req q t y b) :
    ∃ z, FactorsInto z a ∧ FactorsInto z b ∧ Req q t (coeff q f a b x y) z := by
  induction f generalizing a b x y with
  | x =>
    rw [prefix_zero_only l]
    exact ⟨a,factors_refl_body _,factor_zero_body _,h⟩
  | app f ih =>
    cases b with
    | x => exact ⟨a,factors_refl_body _,factor_zero_body _,h⟩
    | app b =>
      have s := (split_ok b a).2
      obtain ⟨z,g1,g2,c⟩ := ih
        (prefix_strip_app_body (prefix_trans_body (split_prefix_successor_body b a) l))
        g (step s h g)
      refine ⟨z,?_,g1,c⟩
      rw [←s,scale_comm]
      exact factor_splice_body (factor_scale_right_body g1 _) g2

theorem coprime (p : Profile r d j q t) {z : Body}
    (g1 : FactorsInto z (.app q)) (g2 : FactorsInto z t) : z=unit := by
  obtain ⟨a,e⟩ := g1
  obtain ⟨b,f⟩ := g2
  have l : FactorsInto (.app q) (substituteArrow t a) := by
    rw [←f,scale_swap_last,e]; exact ⟨b,rfl⟩
  obtain ⟨u,v⟩ := (cancel p a).mp l
  apply product_unit_left_body (v:=u)
  apply scale_cancel_positive (m:=.app q) (fun h=>nomatch h)
  rw [substitute_assoc,scale_comm u,v,e,scale_comm unit,mul_unit_right]

def inverse (q t : Body) := coeff q t (.app q) t .x (complement q unit).val.val

theorem inverse_ok (p : Profile r d j q t) : Req q t (inverse q t) unit := by
  have h : Req q t .x (.app q) := by
    unfold Req
    rw [mul_zero_right,splice_zero_right]
    exact factors_refl_body _
  have g : Req q t (complement q unit).val.val t := by
    have e := factor_scale_right_body (complement q unit).property t
    rw [scale_comm,mul_splice_right_body,mul_unit_right,splice_comm] at e
    exact e
  obtain ⟨z,g1,g2,v⟩ := invariant _ (prefix_refl t) h g
  rw [coprime p g1 g2] at v
  exact v

def solve (q t s : Body) : Slot q := state q (substituteArrow (inverse q t) s)

theorem solve_ok (p : Profile r d j q t) (s : Body) : Req q t (solve q t s).val s := by
  have k := factor_scale_right_body (inverse_ok p) s
  rw [scale_splice,scale_comm unit,mul_unit_right,substitute_assoc] at k
  exact (transfer ((times (cancel p)).mpr (reaches (solve q t s))) s).mpr k

#print axioms step
#print axioms invariant
#print axioms coprime
#print axioms inverse
#print axioms inverse_ok
#print axioms solve
#print axioms solve_ok
end FreeProofAction.SuffixEuclid
