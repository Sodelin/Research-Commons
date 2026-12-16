import ContextualMarks0528

set_option autoImplicit false
namespace ContextualMarks0528
universe u v w
variable {A : Type u} {T : Type v} {B : Type w}
variable {j : A → A → A} {P : T → A → Prop}

def Same (j : A → A → A) (P : T → A → Prop) (x y : A) : Prop :=
  Ctx j P x y ∧ Ctx j P y x

theorem ctxRefl (x : A) : Ctx j P x x := fun _ _ h => h

def observationalSetoid (j : A → A → A) (P : T → A → Prop) : Setoid A where
  r := Same j P
  iseqv := ⟨fun x => ⟨ctxRefl x, ctxRefl x⟩,
             fun h => ⟨h.2,h.1⟩,
             fun h k => ⟨trans h.1 k.1, trans k.2 h.2⟩⟩

theorem sameJoin {x x' y y' : A} (l : Same j P x x') (r : Same j P y y') :
    Same j P (j x y) (j x' y') :=
  ⟨join l.1 r.1, join l.2 r.2⟩

abbrev Obs (j : A → A → A) (P : T → A → Prop) :=
  Quotient (observationalSetoid j P)

def obsMk (x : A) : Obs j P := Quotient.mk _ x

def obsJoin : Obs j P → Obs j P → Obs j P :=
  Quotient.lift₂ (fun x y => obsMk (j x y))
    (fun _ _ _ _ l r => Quotient.sound (sameJoin l r))

def obsPass (t : T) : Obs j P → Prop :=
  Quotient.lift (P t)
    (fun _ _ h => propext ⟨h.1 .hole t, h.2 .hole t⟩)

theorem obsFaithful (t : T) (x : A) : obsPass t (obsMk x : Obs j P) ↔ P t x :=
  Iff.rfl

theorem greatestExact {R : A → A → Prop}
    (tExact : ∀ x y, R x y → ∀ t, P t x ↔ P t y)
    (L : ∀ x y z, R x y → R (j x z) (j y z))
    (U : ∀ x y z, R x y → R (j z x) (j z y))
    {x y : A} (h : R x y) : Same j P x y := by
  constructor
  · exact greatest (fun x y e t => (tExact x y e t).mp) L U h
  · exact greatest (R := fun a b => R b a)
      (fun x y e t => (tExact y x e t).mpr)
      (fun _ _ z e => L _ _ z e) (fun _ _ z e => U _ _ z e) h

theorem exactKernel {k : B → B → B} {S : T → B → Prop} {f : A → B}
    (mul : ∀ x y, f (j x y) = k (f x) (f y))
    (pass : ∀ t x, S t (f x) ↔ P t x)
    {x y : A} (h : f x = f y) : Same j P x y :=
  greatestExact (R := fun a b => f a = f b)
    (fun a b e t => (pass t a).symm.trans (e ▸ pass t b))
    (fun a b z e => (mul a z).trans ((congrArg (fun q => k q (f z)) e).trans (mul b z).symm))
    (fun a b z e => (mul z a).trans ((congrArg (k (f z)) e).trans (mul z b).symm)) h

/-- The graph version needs no global choice of representatives. -/
theorem uniqueFactorGraph {k : B → B → B} {S : T → B → Prop} {f : A → B}
    (mul : ∀ x y, f (j x y) = k (f x) (f y))
    (pass : ∀ t x, S t (f x) ↔ P t x)
    (surj : ∀ b, ∃ x, f x = b) (b : B) :
    ∃ q : Obs j P, (∃ x, f x = b ∧ obsMk x = q) ∧
      ∀ q' : Obs j P, (∃ y, f y = b ∧ obsMk y = q') → q' = q := by
  obtain ⟨x, hx⟩ := surj b
  refine ⟨obsMk x, ⟨x, hx, rfl⟩, ?_⟩
  intro q' hg
  obtain ⟨y, hy, rfl⟩ := hg
  exact Quotient.sound (exactKernel mul pass (hy.trans hx.symm))

theorem existsUniqueFactor {k : B → B → B} {S : T → B → Prop} {f : A → B}
    (mul : ∀ x y, f (j x y) = k (f x) (f y))
    (pass : ∀ t x, S t (f x) ↔ P t x)
    (surj : ∀ b, ∃ x, f x = b) :
    ∃ g : B → Obs j P,
      (∀ x, g (f x) = obsMk x) ∧
      (∀ g' : B → Obs j P, (∀ x, g' (f x) = obsMk x) → g' = g) := by
  classical
  let g : B → Obs j P := fun b => obsMk (Classical.choose (surj b))
  have g_spec (x : A) : g (f x) = obsMk x :=
    Quotient.sound (exactKernel mul pass (Classical.choose_spec (surj (f x))))
  refine ⟨g, g_spec, ?_⟩
  intro g' spec
  funext b
  obtain ⟨x, rfl⟩ := surj b
  exact (spec x).trans (g_spec x).symm

theorem factorProperties {k : B → B → B} {S : T → B → Prop} {f : A → B}
    (mul : ∀ x y, f (j x y) = k (f x) (f y))
    (pass : ∀ t x, S t (f x) ↔ P t x)
    (surj : ∀ b, ∃ x, f x = b)
    {g : B → Obs j P} (factor : ∀ x, g (f x) = obsMk x) :
    (∀ a b, g (k a b) = obsJoin (g a) (g b)) ∧
    (∀ t b, obsPass t (g b) ↔ S t b) ∧
    (∀ q, ∃ b, g b = q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := surj a
    obtain ⟨y, rfl⟩ := surj b
    rw [←mul, factor, factor, factor]
    rfl
  · intro t b
    obtain ⟨x, rfl⟩ := surj b
    rw [factor]
    exact (obsFaithful t x).trans (pass t x).symm
  · intro q
    refine Quotient.inductionOn q ?_
    intro x
    exact ⟨f x, factor x⟩

def IsMeet (x y m : A) : Prop :=
  Ctx j P m x ∧ Ctx j P m y ∧ ∀ z, Ctx j P z x → Ctx j P z y → Ctx j P z m

theorem rulesIffMeet :
    ((∀ x y, Ctx j P (j x y) x) ∧
     (∀ x y, Ctx j P (j x y) y) ∧
     (∀ x, Ctx j P x (j x x))) ↔
    ∀ x y, IsMeet (j := j) (P := P) x y (j x y) := by
  constructor
  · intro ⟨wL, wR, c⟩ x y
    exact ⟨wL x y, wR x y, fun z zx zy => trans (c z) (join zx zy)⟩
  · intro h
    exact ⟨fun x y => (h x y).1, fun x y => (h x y).2.1,
      fun x => (h x x).2.2 x (ctxRefl x) (ctxRefl x)⟩

theorem meetExchange
    (h : ∀ x y, IsMeet (j := j) (P := P) x y (j x y))
    (x y : A) : Same j P (j x y) (j y x) :=
  ⟨(h y x).2.2 _ (h x y).2.1 (h x y).1,
   (h x y).2.2 _ (h y x).2.1 (h y x).1⟩

#print axioms obsFaithful
#print axioms greatestExact
#print axioms exactKernel
#print axioms uniqueFactorGraph
#print axioms existsUniqueFactor
#print axioms factorProperties
#print axioms rulesIffMeet
#print axioms meetExchange
end ContextualMarks0528
