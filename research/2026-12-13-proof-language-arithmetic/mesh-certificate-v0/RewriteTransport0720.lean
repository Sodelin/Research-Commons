import AdditiveProbe0718

namespace RewriteTransport0720
open AdditiveProbe0718 (Expr)

inductive Cert : Expr → Expr → Prop where
  | rightEmpty (x) : Cert (.a x .z) x
  | rightStroke (x y) : Cert (.a x (.s y)) (.s (.a x y))
  | stroke {x y} : Cert x y → Cert (.s x) (.s y)
  | chain {x y t} : Cert x y → Cert y t → Cert x t
  | refl (x) : Cert x x
  | flip {x y} : Cert x y → Cert y x
  | pool {x y u v} : Cert x u → Cert y v → Cert (.a x y) (.a u v)

structure Model where
  D : Type
  empty : D
  step : D → D
  plus : D → D → D
  zeroLaw : ∀ x, plus x empty = x
  succLaw : ∀ x y, plus x (step y) = step (plus x y)

def meaning (M : Model) (ρ : Nat → M.D) : Expr → M.D
  | .z => M.empty
  | .s x => M.step (meaning M ρ x)
  | .v i => ρ i
  | .a x y => M.plus (meaning M ρ x) (meaning M ρ y)

theorem transports (M : Model) (ρ : Nat → M.D) {x y : Expr} (c : Cert x y) :
    meaning M ρ x = meaning M ρ y := by
  induction c with
  | rightEmpty x => exact M.zeroLaw _
  | rightStroke x y => exact M.succLaw _ _
  | stroke _ ih => exact congrArg M.step ih
  | chain _ _ h k => exact h.trans k
  | refl x => rfl
  | flip _ h => exact h.symm
  | pool _ _ h k =>
    change M.plus _ _ = M.plus _ _
    rw [h,k]

def twoPoint : Model where
  D := Bool
  empty := false
  step := id
  plus := fun x _ => x
  zeroLaw := fun _ => rfl
  succLaw := fun _ _ => rfl

theorem rejects_open_left_identity : ¬ Cert (.a .z (.v 0)) (.v 0) :=
  fun c => Bool.noConfusion (transports twoPoint (fun _ => true) c)

theorem ordinary_left_identity (ρ : Nat → Nat) :
    AdditiveProbe0718.value ρ (.a .z (.v 0)) =
      AdditiveProbe0718.value ρ (.v 0) := Nat.zero_add _

def tally : Nat → Expr
  | 0 => .z
  | n+1 => .s (tally n)

theorem accepts_each_tally (n : Nat) : Cert (.a .z (tally n)) (tally n) := by
  induction n with
  | zero => exact Cert.rightEmpty .z
  | succ n ih => exact Cert.chain (Cert.rightStroke .z _) (Cert.stroke ih)

theorem proof_and_refusal :
    (∀ n, Cert (.a .z (tally n)) (tally n)) ∧
    ¬ Cert (.a .z (.v 0)) (.v 0) :=
  ⟨accepts_each_tally,rejects_open_left_identity⟩

#print axioms transports
#print axioms ordinary_left_identity
#print axioms proof_and_refusal
end RewriteTransport0720
