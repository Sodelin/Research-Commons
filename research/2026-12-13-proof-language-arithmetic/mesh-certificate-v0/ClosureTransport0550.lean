import Init
set_option autoImplicit false
namespace ClosureTransport0550

structure Order (A : Type) where
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

def Mono {A B : Type} (s : Order A) (t : Order B) (f : A → B) : Prop :=
  ∀ {a b}, s.le a b → t.le (f a) (f b)

structure Closure {A : Type} (s : Order A) where
  run : A → A
  mono : Mono s s run
  ext : ∀ a, s.le a (run a)
  idem : ∀ a, s.le (run (run a)) (run a)

section Transport
variable {A B : Type} (s : Order A) (t : Order B)
variable (P : A → B) (R : B → A)
variable (adj : ∀ a b, t.le (P a) b ↔ s.le a (R b))

include adj in
theorem pMono : Mono s t P := by
  intro a b h
  exact (adj _ _).mpr (s.trans h ((adj b (P b)).mp (t.refl _)))

include adj in
theorem rMono : Mono t s R := by
  intro b c h
  exact (adj _ _).mp (t.trans ((adj (R b) b).mpr (s.refl _)) h)

variable (C : Closure t)

def pull : Closure s := {
  run := fun x => R (C.run (P x))
  mono := fun h => rMono s t P R adj (C.mono (pMono s t P R adj h))
  ext := fun x => (adj _ _).mp (C.ext (P x))
  idem := fun x => rMono s t P R adj (t.trans
    (C.mono ((adj (R (C.run (P x))) (C.run (P x))).mpr (s.refl _))) (C.idem _))
}

theorem rule_iff (a x : A) :
    s.le a (pull s t P R adj C |>.run x) ↔ t.le (P a) (C.run (P x)) :=
  (adj _ _).symm

/-- Exact projection requires precisely recombination on the locally closed output. -/
theorem exact_projection_iff (x : A) :
    (let D := pull s t P R adj C
     t.le (C.run (P x)) (P (D.run x)) ∧ t.le (P (D.run x)) (C.run (P x))) ↔
    t.le (C.run (P x)) (P (R (C.run (P x)))) := by
  exact ⟨And.left, fun h => ⟨h, (adj _ _).mpr (s.refl _)⟩⟩

theorem recheck_projection (x : A) :
    let D := pull s t P R adj C
    t.le (C.run (P x)) (C.run (P (D.run x))) ∧
      t.le (C.run (P (D.run x))) (C.run (P x)) := by
  let D := pull s t P R adj C
  exact ⟨C.mono (pMono s t P R adj (D.ext x)),
    t.trans (C.mono ((adj _ _).mpr (s.refl _))) (C.idem _)⟩

/-- The stable global objects are exactly restrictions of stable local
objects, up to equivalence in the global preorder. -/
theorem fixed_class_iff (x : A) :
    let D := pull s t P R adj C
    s.le (D.run x) x ↔
      ∃ b, t.le (C.run b) b ∧ s.le x (R b) ∧ s.le (R b) x := by
  let D := pull s t P R adj C
  constructor
  · intro hx
    exact ⟨C.run (P x), C.idem _, D.ext x, hx⟩
  · intro ⟨b, hb, hxb, hbx⟩
    have hpx : t.le (P x) b := (adj _ _).mpr hxb
    exact s.trans (rMono s t P R adj (t.trans (C.mono hpx) hb)) hbx

end Transport

section Saturation
variable {A : Type} (s : Order A) (C K : Closure s)

def Closed (F : Closure s) (x : A) : Prop := s.le (F.run x) x

/-- A one-pass check followed by compatibility saturates precisely when
compatibility sends checked inputs to checked outputs. -/
theorem preservation_iff :
    (∀ x, Closed s C x → Closed s C (K.run x)) ↔
    (∀ x, s.le (C.run (K.run x)) (K.run (C.run x))) := by
  constructor
  · intro h x
    exact s.trans (C.mono (K.mono (C.ext x))) (h (C.run x) (C.idem x))
  · intro h x hx
    exact s.trans (h x) (K.mono hx)

theorem least_joint_after_one_pass
    (h : ∀ x, Closed s C x → Closed s C (K.run x)) (x : A) :
    let y := K.run (C.run x)
    s.le x y ∧ Closed s C y ∧ Closed s K y ∧
      ∀ z, s.le x z → Closed s C z → Closed s K z → s.le y z := by
  exact ⟨s.trans (C.ext x) (K.ext _), h _ (C.idem _), K.idem _,
    fun z xz cz kz => s.trans (K.mono (s.trans (C.mono xz) cz)) kz⟩

theorem commute_iff :
    (∀ x, Closed s C x → Closed s C (K.run x)) ∧
    (∀ x, Closed s K x → Closed s K (C.run x)) ↔
    (∀ x, s.le (C.run (K.run x)) (K.run (C.run x)) ∧
          s.le (K.run (C.run x)) (C.run (K.run x))) := by
  constructor
  · intro h x
    exact ⟨(preservation_iff s C K).mp h.1 x, (preservation_iff s K C).mp h.2 x⟩
  · intro h
    exact ⟨(preservation_iff s C K).mpr (fun x => (h x).1),
      (preservation_iff s K C).mpr (fun x => (h x).2)⟩
end Saturation
section Fixture

private def boolOrder : Order Bool where
  le a b := a = true → b = true
  refl _ h := h
  trans h j ha := j (h ha)

private def bits : Order (Bool × Bool) where
  le a b := boolOrder.le a.1 b.1 ∧ boolOrder.le a.2 b.2
  refl _ := ⟨boolOrder.refl _, boolOrder.refl _⟩
  trans h j := ⟨boolOrder.trans h.1 j.1, boolOrder.trans h.2 j.2⟩

private theorem into_or {a b : Bool} (h : a = true ∨ b = true) :
    (a || b) = true := by cases a <;> cases b <;> simp_all

private theorem out_of_or {a b : Bool} (h : (a || b) = true) :
    a = true ∨ b = true := by cases a <;> cases b <;> simp_all

/-- Independent first-coordinate check; no information crosses coordinates. -/
private def localCheck : Closure bits where
  run x := (true, x.2)
  mono h := ⟨fun _ => rfl, h.2⟩
  ext _ := ⟨fun _ => rfl, fun h => h⟩
  idem _ := ⟨fun h => h, fun h => h⟩

/-- Compatibility requires that whenever the first bit is on, the second is on. -/
private def compatibility : Closure bits where
  run x := (x.1, x.1 || x.2)
  mono h := ⟨h.1, fun hx => into_or ((out_of_or hx).elim
    (fun u => Or.inl (h.1 u)) (fun v => Or.inr (h.2 v)))⟩
  ext _ := ⟨fun h => h, fun h => into_or (Or.inr h)⟩
  idem _ := ⟨fun h => h, fun h => (out_of_or h).elim
    (fun u => into_or (Or.inl u)) (fun u => u)⟩

theorem noncommuting_checks :
    localCheck.run (compatibility.run (false, false)) = (true, false) ∧
    compatibility.run (localCheck.run (false, false)) = (true, true) ∧
    ¬ Closed bits compatibility (localCheck.run (compatibility.run (false, false))) := by
  exact ⟨rfl, rfl, fun h => Bool.noConfusion (h.2 rfl)⟩

private def embed (x : Bool) : Bool × Bool := (x, false)
private def forget (x : Bool × Bool) : Bool := x.1
private theorem bitsAdj (a : Bool) (b : Bool × Bool) :
    bits.le (embed a) b ↔ boolOrder.le a (forget b) :=
  ⟨And.left, fun h => ⟨h, fun hf => Bool.noConfusion hf⟩⟩

theorem projection_can_lose_information :
    let D := pull boolOrder bits embed forget bitsAdj compatibility
    embed (D.run true) = (true, false) ∧
      compatibility.run (embed true) = (true, true) := by
  exact ⟨rfl, rfl⟩

end Fixture
end ClosureTransport0550
