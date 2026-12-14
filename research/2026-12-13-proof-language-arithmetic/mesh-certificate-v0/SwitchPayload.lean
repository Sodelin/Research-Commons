import Init
set_option autoImplicit false

/-! # A switch bank with an independent public reading and private payload
Research checkpoint for Nolan. Here "hidden" means invisible to the specified
reading, not secret from someone who sees the raw switch settings.
No clock, trace, finite enumeration or choice is used by the main proofs.
-/
namespace SwitchPayload

def flip (a b : Bool) : Bool := if a then !b else b

theorem undo_flip (a b : Bool) : flip a (flip a b) = b := by
  cases a <;> cases b <;> rfl

section Bank
variable {P : Type} (summary : P → Bool)

def encode (visible : Bool) (payload : P) : P × Bool :=
  (payload, flip (summary payload) visible)

def read (raw : P × Bool) : Bool :=
  flip (summary raw.1) raw.2

theorem read_encoded (v : Bool) (p : P) :
    read summary (encode summary v p) = v :=
  undo_flip (summary p) v

theorem recover_raw (raw : P × Bool) :
    encode summary (read summary raw) raw.1 = raw := by
  cases raw with
  | mk p c => exact congrArg (Prod.mk p) (undo_flip (summary p) c)

-- Every public reading and every payload occur together in exactly one raw state.
theorem unique_raw (v : Bool) (p : P) :
    ∃ raw : P × Bool, (read summary raw = v ∧ raw.1 = p) ∧
      ∀ other : P × Bool, read summary other = v → other.1 = p → other = raw := by
  refine ⟨encode summary v p, ⟨read_encoded summary v p, rfl⟩, ?_⟩
  intro other h k
  exact (recover_raw summary other).symm.trans (by rw [h,k])

def acting (public : Bool → Bool) (payload : P → P) (raw : P × Bool) : P × Bool :=
  encode summary (public (read summary raw)) (payload raw.1)

theorem action_read (public : Bool → Bool) (payload : P → P) (raw : P × Bool) :
    read summary (acting summary public payload raw) = public (read summary raw) :=
  read_encoded summary _ _

theorem hidden_public_commute (public : Bool → Bool) (payload : P → P) (raw : P × Bool) :
    acting summary public id (acting summary id payload raw) =
      acting summary id payload (acting summary public id raw) := by
  unfold acting
  rw [read_encoded, read_encoded]
  rfl

end Bank

-- An arbitrary supplied family of future observations, no string of moves.
section Observations
variable {S O C : Type} (observe : C → S → O)

def Indistinguishable (x y : S) : Prop := ∀ c, observe c x = observe c y

theorem write_criterion (write : S → S) :
    (∀ x, Indistinguishable observe (write x) x) ↔
      ∀ c x, observe c (write x) = observe c x :=
  ⟨fun h c x => h x c, fun h x c => h c x⟩

-- Concrete leak: first coordinate is the public lamp; a future swap reveals
-- the second coordinate even though writing it did not change the lamp now.
theorem hidden_now_not_later :
    let x := (false, false)
    let y := (false, true)
    x.1 = y.1 ∧ x.2 ≠ y.2 := by
  exact ⟨rfl, Bool.noConfusion⟩
end Observations

-- A behavior may remain hidden only relative to the operations allowed later.
section Continuations
variable {S O : Type} (obs : S → O) (allowed : (S → S) → Prop)

def SameFuture (x y : S) : Prop := ∀ f, allowed f → obs (f x) = obs (f y)

theorem preserved {x y : S} (h : SameFuture obs allowed x y)
    (close : ∀ f g, allowed f → allowed g → allowed (fun z => f (g z)))
    {g : S → S} (hg : allowed g) : SameFuture obs allowed (g x) (g y) :=
  fun f hf => h (fun z => f (g z)) (close f g hf hg)

theorem maximal {R : S → S → Prop}
    (visible : ∀ x y, R x y → obs x = obs y)
    (stable : ∀ f, allowed f → ∀ x y, R x y → R (f x) (f y))
    {x y : S} (h : R x y) : SameFuture obs allowed x y :=
  fun f hf => visible _ _ (stable f hf _ _ h)

theorem current_read {x y : S} (identity : allowed id)
    (h : SameFuture obs allowed x y) : obs x = obs y := h id identity
end Continuations

#print axioms preserved
#print axioms maximal
#print axioms unique_raw
#print axioms hidden_public_commute
#print axioms write_criterion
#print axioms hidden_now_not_later
end SwitchPayload

/-!
## Six-lane audit

1. Lean: unique encoding for each reading and arbitrary input payload type
   with one correction switch and any supplied Boolean summary. The public
   action and payload action commute for the independently lifted operations.
   With identity and composition closed future operations, SameFuture is
   the largest stable relation inside equal present readings.
2. Capacity (hand): for n independent binary switches, the parity fibers
   have equal size: flip a fixed switch to pair them. With parity fixed,
   the other n-1 settings can be chosen freely and determine the correction.
   Recovering the settings is not recovering the order of past flips.
3. Robustness (hand): for e coordinate flips and s marked erasures, distinct
   payloads under the same public reading are always distinguishable exactly
   when their codewords are more than 2e+s positions apart. Necessity:
   erase disagreements then split the remaining disagreements between the
   two flip budgets whenever possible. Coordinate bounds do not cover
   correlated faults unless fault supports are modeled explicitly.
4. General grouping (hand): an actual observation fiber has exactly the
   capacity of that fiber. Under a read-preserving group action from a fixed
   state the reachable capacity is the orbit, i.e. the left cosets of the
   stabilizer. No coset representatives are required. This need not be a
   quotient group or a parity code.
5. Proof seam (hand): two proof legs with the same exposed tag can still
   require disjoint hidden witnesses. Safe composition needs a shared
   witness, or a checked common refinement. For regular real names,
   intersecting certified error intervals at every cofinal stage implies
   the same limit. A label, padded bits, and finite agreement do not certify
   that condition without an argument valid at arbitrarily fine stages.
6. Dynamics (hand audit and Lean abstract boundary): the specified future
   operations determine whether the payload ever leaks. A swap already
   defeats the one-read guarantee. For reversible visible operations, a
   hidden write stays hidden exactly when every conjugate by an allowed
   visible operation still preserves the reading. Commutation is sufficient
   but not necessary. No privacy against an unmodeled observer is asserted.

The capacity, noise, orbit and real-name claims above are hand scope notes;
the declarations above are the checked Lean boundary.
-/
