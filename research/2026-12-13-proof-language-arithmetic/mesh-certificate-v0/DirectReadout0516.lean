set_option autoImplicit false
namespace DirectReadout0516
universe u v w z
variable {State : Type u} {Input : Type v} {Output : Type w} {Middle : Type z}
def Stable (C : State → Prop) (r : State → Input) (q : State → Output) : Prop :=
  ∀ x y, C x → C y → r x = r y → q x = q y
def Compatible (C : State → Prop) (r : State → Input) (q : State → Output)
    (d : Input) (v : Output) : Prop :=
  ∃ x, C x ∧ r x = d ∧ q x = v
def Reads (C : State → Prop) (r : State → Input) (q : State → Output) (eval : Input → Output) : Prop :=
  ∀ x, C x → eval (r x) = q x
theorem readoutStable {C : State → Prop} {r : State → Input} {q : State → Output}
    {eval : Input → Output} (ok : Reads C r q eval) : Stable C r q :=
  fun x y hx hy h => (ok x hx).symm.trans ((congrArg eval h).trans (ok y hy))
theorem collision {C : State → Prop} {r : State → Input} {q : State → Output}
    {x y : State} (a : C x) (b : C y) (h : r x = r y) (n : q x ≠ q y) :
    ¬ ∃ eval, Reads C r q eval :=
  fun ⟨_,ok⟩ => n (readoutStable ok x y a b h)
theorem exactRelation {C : State → Prop} {r : State → Input} {q : State → Output} :
    Stable C r q ↔ ∀ d v w, Compatible C r q d v → Compatible C r q d w → v = w :=
  ⟨fun f _ _ _ ⟨x,c,r0,v0⟩ ⟨y,k,r1,v1⟩ =>
     v0.symm.trans ((f x y c k (r0.trans r1.symm)).trans v1),
   fun f x y c h E => f (r y) (q x) (q y) ⟨x,c,E,rfl⟩ ⟨y,h,rfl,rfl⟩⟩
theorem substituteWitness {C : State → Prop} {r : State → Input} {q : State → Output}
    (lift : Input → State) (ok : Stable C r q)
    (fits : ∀ x, C x → C (lift (r x))) (readBack : ∀ x, C x → r (lift (r x)) = r x) :
    Reads C r q (fun d => q (lift d)) :=
  fun x a => ok _ _ (fits x a) a (readBack x a)
theorem compose {C : State → Prop} {r : State → Input} {m : State → Middle}
    {q : State → Output} {g : Input → Middle} {h : Middle → Output}
    (a : Reads C r m g) (b : Reads C m q h) : Reads C r q (fun d => h (g d)) :=
  fun x c => (congrArg h (a x c)).trans (b x c)
#print axioms exactRelation
#print axioms collision
#print axioms substituteWitness
#print axioms compose
end DirectReadout0516
