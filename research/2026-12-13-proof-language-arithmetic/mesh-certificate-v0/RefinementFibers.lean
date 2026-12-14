import Init
set_option autoImplicit false
namespace RefinementFibers
universe u v

def Fiber {A : Type u} {B : Type v} (q : A → B) (b : B) := {a : A // q a = b}

def restrict {A : Type u} {B : Type v} (q : A → B) (R : A → A → Prop)
    (b : B) (x y : Fiber q b) : Prop := R x.val y.val

def glue {A : Type u} {B : Type v} (q : A → B)
    (L : ∀ b, Fiber q b → Fiber q b → Prop) (x y : A) : Prop :=
  ∃ b, ∃ hx : q x = b, ∃ hy : q y = b, L b ⟨x,hx⟩ ⟨y,hy⟩

theorem restrict_equiv {A : Type u} {B : Type v} (q : A → B)
    (R : A → A → Prop) (h : Equivalence R) (b : B) : Equivalence (restrict q R b) :=
  ⟨fun x => h.refl x.val, fun p => h.symm p, fun p r => h.trans p r⟩

theorem glue_refines {A : Type u} {B : Type v} (q : A → B)
    (L : ∀ b, Fiber q b → Fiber q b → Prop) {x y : A} (h : glue q L x y) :
    q x = q y := by
  obtain ⟨b,hx,hy,_⟩ := h
  exact hx.trans hy.symm

theorem transport {A : Type u} {B : Type v} (q : A → B)
    (L : ∀ b, Fiber q b → Fiber q b → Prop) {x y : A}
    (h : glue q L x y) {b : B} (hx : q x = b) (hy : q y = b) :
    L b ⟨x,hx⟩ ⟨y,hy⟩ := by
  obtain ⟨c,h₁,h₂,p⟩ := h
  have e : c=b := h₁.symm.trans hx
  cases e
  exact p

theorem glue_equiv {A : Type u} {B : Type v} (q : A → B)
    (L : ∀ b, Fiber q b → Fiber q b → Prop) (h : ∀ b, Equivalence (L b)) :
    Equivalence (glue q L) := by
  constructor
  · intro x
    exact ⟨q x,rfl,rfl,(h (q x)).refl ⟨x,rfl⟩⟩
  · intro x y p
    obtain ⟨b,hx,hy,p⟩ := p
    exact ⟨b,hy,hx,(h b).symm p⟩
  · intro x y z p r
    obtain ⟨b,hx,hy,p⟩ := p
    have hz : q z = b := (glue_refines q L r).symm.trans hy
    exact ⟨b,hx,hz,(h b).trans p (transport q L r hy hz)⟩

theorem restrict_glue {A : Type u} {B : Type v} (q : A → B)
    (L : ∀ b, Fiber q b → Fiber q b → Prop) (b : B) (x y : Fiber q b) :
    restrict q (glue q L) b x y ↔ L b x y :=
  ⟨fun h => transport q L h x.property y.property,
   fun h => ⟨b,x.property,y.property,h⟩⟩

theorem glue_restrict {A : Type u} {B : Type v} (q : A → B) (R : A → A → Prop)
    (refines : ∀ {x y}, R x y → q x = q y) (x y : A) :
    glue q (restrict q R) x y ↔ R x y :=
  ⟨fun ⟨_,_,_,h⟩ => h, fun h => ⟨q y,refines h,rfl,h⟩⟩

theorem glue_order_iff {A : Type u} {B : Type v} (q : A → B)
    (L K : ∀ b, Fiber q b → Fiber q b → Prop) :
    (∀ x y, glue q L x y → glue q K x y) ↔
    (∀ b x y, L b x y → K b x y) :=
  ⟨fun h b x y p => (restrict_glue q K b x y).mp
    (h x.val y.val ((restrict_glue q L b x y).mpr p)),
   fun h _ _ ⟨b,hx,hy,p⟩ => ⟨b,hx,hy,h b _ _ p⟩⟩

theorem lower_bound_iff {A : Type u} {B : Type v} (q : A → B)
    (R : A → A → Prop) (refines : ∀ {x y}, R x y → q x = q y)
    (L : ∀ b, Fiber q b → Fiber q b → Prop) :
    (∀ x y, R x y → glue q L x y) ↔
    (∀ b x y, restrict q R b x y → L b x y) :=
  ⟨fun h b x y p => (restrict_glue q L b x y).mp (h _ _ p),
   fun h _ y p => ⟨q y,refines p,rfl,h (q y) _ _ p⟩⟩

def quotientBlock {A : Type u} (S : Setoid A) (a : A) : Quotient S :=
  Quotient.mk S a

theorem quotient_refines {A : Type u} (S : Setoid A) (R : A → A → Prop)
    (x y : A) :
    glue (quotientBlock S) (restrict (quotientBlock S) R) x y ↔ (R x y ∧ S.r x y) := by
  refine ⟨?_,?_⟩
  · intro h
    have eq : quotientBlock S x = quotientBlock S y :=
      glue_refines (quotientBlock S) (restrict (quotientBlock S) R) h
    obtain ⟨b,hx,hy,p⟩ := h
    exact ⟨p,Quotient.exact eq⟩
  · intro h
    exact ⟨quotientBlock S y,Quotient.sound h.2,rfl,h.1⟩

#print axioms glue_equiv
#print axioms restrict_glue
#print axioms glue_restrict
#print axioms glue_order_iff
#print axioms lower_bound_iff
#print axioms quotient_refines
end RefinementFibers
