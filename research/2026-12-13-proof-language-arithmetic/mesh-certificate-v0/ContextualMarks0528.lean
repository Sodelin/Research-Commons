set_option autoImplicit false
namespace ContextualMarks0528
universe u v
variable {A : Type u} {T : Type v}
inductive Context (A : Type u) where
  | hole : Context A
  | left : Context A → A → Context A
  | right : A → Context A → Context A
def eval (j : A → A → A) : Context A → A → A
  | .hole,x => x
  | .left c y,x => j (eval j c x) y
  | .right y c,x => j y (eval j c x)
def embed : Context A → Context A → Context A
  | .hole,i => i
  | .left c y,i => .left (embed c i) y
  | .right y c,i => .right y (embed c i)
theorem embed_eval (j : A → A → A) (c i : Context A) (x : A) :
    eval j (embed c i) x = eval j c (eval j i x) := by
  induction c with
  | hole => rfl
  | left c y ih => exact congrArg (fun v => j v y) ih
  | right y c ih => exact congrArg (j y) ih
def Ctx (j : A → A → A) (P : T → A → Prop) (x y : A) : Prop :=
  ∀ c t, P t (eval j c x) → P t (eval j c y)
theorem trans {j : A → A → A} {P : T → A → Prop} {x y z : A}
    (a : Ctx j P x y) (b : Ctx j P y z) : Ctx j P x z :=
  fun c t p => b c t (a c t p)
theorem plugs {j : A → A → A} {P : T → A → Prop} {x y : A}
    (a : Ctx j P x y) (i : Context A) : Ctx j P (eval j i x) (eval j i y) := by
  intro c t h
  rw [←embed_eval j c i y]
  apply a (embed c i) t
  rwa [embed_eval j c i x]
theorem join {j : A → A → A} {P : T → A → Prop} {x x' y y' : A}
    (l : Ctx j P x x') (r : Ctx j P y y') : Ctx j P (j x y) (j x' y') :=
  trans (plugs l (.left .hole y)) (plugs r (.right x' .hole))
theorem greatest {j : A → A → A} {P : T → A → Prop} {R : A → A → Prop}
    (test : ∀ x y, R x y → ∀ t, P t x → P t y)
    (L : ∀ x y z, R x y → R (j x z) (j y z))
    (U : ∀ x y z, R x y → R (j z x) (j z y))
    {x y : A} (h : R x y) : Ctx j P x y := by
  intro c t p
  have H (k : Context A) : R (eval j k x) (eval j k y) := by
    induction k with
    | hole => exact h
    | left _ z ih => exact L _ _ z ih
    | right z _ ih => exact U _ _ z ih
  exact test _ _ (H c) t p
/-- The right residual is exactly a greatest admissible antecedent. -/
theorem residual {j : A → A → A} {P : T → A → Prop} {a b r : A} :
    (∀ x, Ctx j P (j a x) b ↔ Ctx j P x r) ↔
      (Ctx j P (j a r) b ∧ ∀ x, Ctx j P (j a x) b → Ctx j P x r) :=
  ⟨fun h => ⟨(h r).mpr (fun _ _ p => p),fun x => (h x).mp⟩,
   fun ⟨h,g⟩ x => ⟨g x,fun e => trans (plugs e (.right a .hole)) h⟩⟩
#print axioms trans
#print axioms plugs
#print axioms greatest
#print axioms residual
end ContextualMarks0528

namespace ContextualMarks0528
abbrev bitTest (_ : Unit) (b : Bool) : Prop := b = true
theorem bitObservation : Ctx (· && ·) bitTest false true := by
  refine greatest (j:=fun x y : Bool => x && y) (P:=bitTest)
    (R:=fun x y : Bool => x = true → y = true) ?_ ?_ ?_ (fun h => Bool.noConfusion h)
  · exact fun _ _ h _ => h
  · intro x y z r
    cases z with
    | false => cases x <;> exact fun h => Bool.noConfusion h
    | true =>
      cases x
      · exact fun h => Bool.noConfusion h
      · cases y
        · exact fun _ => r rfl
        · exact fun h => h
  · intro x y z r
    cases z with
    | false => exact fun h => Bool.noConfusion h
    | true => exact r
theorem bitNotIdentity : (false : Bool) ≠ true := fun h => Bool.noConfusion h
#print axioms bitObservation
#print axioms bitNotIdentity
end ContextualMarks0528

