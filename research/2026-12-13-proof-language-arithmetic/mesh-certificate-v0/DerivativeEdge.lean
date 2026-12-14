import DerivativeLock
set_option autoImplicit false
namespace DerivativeEdge
open ModulusZone (Value)
open RelationalTail (Family Supply Late Cauchy Lower Upper)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open NamedGraph (constant Agree)
open CutAudit (lt)
open DerivativeLock (Correct)
open ReverseLocal (atPoint)

def P (_ : Value) := constant (atom 0)

private theorem fixed (x : Value) : Supply (constant x) ∧ Cauchy (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_⟩
  intro k hk
  refine ⟨0,?_⟩
  rintro y w ⟨_,_,a⟩ ⟨_,_,b⟩ h
  change y=x at a
  change w=x at b
  subst y w
  exact noLt (refl _) (RelationalTail.pos hk h)

theorem supplied (a b : Value) : EndpointTest.Supplied P a b :=
  fun x _ _ n => ⟨_,n,Nat.le_refl _,x,rfl,rfl⟩

private theorem flat (x : Value) : Agree (atPoint P x) (constant (atom 0)) := by
  have drop {n : Nat} {y : Value} (h : Late (atPoint P x) n y) :
      Late (constant (atom 0)) n y := by
    obtain ⟨i,e,_,_,w⟩ := h
    exact ⟨i,e,w⟩
  have c := (fixed (atom 0)).2
  constructor <;> intro k hk <;> obtain ⟨n,f⟩ := c k hk
  · exact ⟨n,fun _ _ u v => f _ _ (drop u) v⟩
  exact ⟨n,fun _ _ u v => f _ _ u (drop v)⟩

theorem arbitrary (a y : Value) :
    Correct P a a (Lower (constant a)) (Upper (constant a)) (constant y) := by
  obtain ⟨s,c⟩ := fixed a
  obtain ⟨t,d⟩ := fixed (atom 0)
  obtain ⟨v,w⟩ := fixed y
  refine ⟨_,_,s,c,fun _ => ⟨Iff.rfl,Iff.rfl⟩,t,d,v,w,fun x _ _ _ => flat x,?_⟩
  intro k hk
  refine ⟨1,positive 0,?_⟩
  intro x ax xa apart _
  rcases (SignedQuotient.direction s c).mp apart with ⟨i,p,n,g⟩ | ⟨i,p,n,g⟩
  · exact False.elim (noLt ax (RelationalTail.pos p (g a ⟨n,Nat.le_refl _,rfl⟩)))
  exact False.elim (noLt xa (RelationalTail.pos p (g a ⟨n,Nat.le_refl _,rfl⟩)))

theorem failure (a : Value) :
    Correct P a a (Lower (constant a)) (Upper (constant a)) (constant (atom 0)) ∧
    Correct P a a (Lower (constant a)) (Upper (constant a)) (constant (atom 1)) ∧
    ¬Agree (constant (atom 0)) (constant (atom 1)) := by
  refine ⟨arbitrary _ _,arbitrary _ _,?_⟩
  intro e
  obtain ⟨n,t⟩ := e.2 1 (positive 0)
  exact t (atom 1) (atom 0) ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩
    (by unfold RelationalTail.Sep atom;decide)

#print axioms supplied
#print axioms arbitrary
#print axioms failure
end DerivativeEdge
