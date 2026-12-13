import Init
namespace WitnessArithmetic

inductive Body where
  | stop : Body
  | next : Body → Body

def splice (u : Body) : Body → Body
  | .stop => u
  | .next v => .next (splice u v)

def product (u : Body) : Body → Body
  | .stop => .stop
  | .next v => splice (product u v) u

def run {A : Type} (step : A → A) : Body → A → A
  | .stop, a => a
  | .next n, a => step (run step n a)

inductive Pass {A : Type} (step : A → A) : Body → A → A → Prop
  | stop (a) : Pass step .stop a a
  | next : Pass step n a b → Pass step (.next n) a (step b)

theorem pass_of_run {A : Type} (step : A → A) (a : A) :
    (n : Body) → Pass step n a (run step n a)
  | .stop => .stop a
  | .next n => .next (pass_of_run step a n)

theorem pass_readback {A : Type} {step : A → A} {n a b}
    (p : Pass step n a b) : run step n a = b := by
  induction p with
  | stop => rfl
  | next _ ih => exact congrArg step ih

theorem pass_iff {A : Type} {step : A → A} {n a b} :
    Pass step n a b ↔ run step n a = b :=
  ⟨pass_readback, fun h => h ▸ pass_of_run step a n⟩

theorem run_splice {A : Type} (step : A → A) (u : Body) (a : A) :
    (v : Body) → run step (splice u v) a = run step v (run step u a)
  | .stop => rfl
  | .next v => congrArg step (run_splice step u a v)

inductive Block {A : Type} (step : A → A) (u : Body) : Body → A → A → Prop
  | stop (a) : Block step u .stop a a
  | next : Block step u v a b → Pass step u b c → Block step u (.next v) a c

theorem block_flatten {A : Type} {step : A → A} {u v a b}
    (p : Block step u v a b) : Pass step (product u v) a b := by
  induction p with
  | stop => exact .stop _
  | @next v a b c h k ih =>
    apply pass_iff.mpr
    change run step (splice (product u v) u) a = c
    rw [run_splice, pass_readback ih]
    exact pass_readback k

theorem block_of_run {A : Type} (step : A → A) (u : Body) (a : A) :
    (v : Body) → Block step u v a (run step (product u v) a)
  | .stop => .stop a
  | .next v => by
    change Block step u (.next v) a (run step (splice (product u v) u) a)
    rw [run_splice]
    exact .next (block_of_run step u a v) (pass_of_run step _ u)

theorem block_iff {A : Type} {step : A → A} {u v a b} :
    Block step u v a b ↔ Pass step (product u v) a b :=
  ⟨block_flatten, fun h => (pass_readback h) ▸ block_of_run step u a v⟩

def Generated {A : Type} (step : A → A) (z x : A) : Prop :=
  ∃ n, Pass step n z x

def LocalProduct {A : Type} (step : A → A) (z x y v : A) : Prop :=
  ∃ m n, Pass step m z x ∧ Pass step n z y ∧ Block step m n z v

theorem localProduct_domain {A : Type} (step : A → A) (z x y : A) :
    (∃ v, LocalProduct step z x y v) ↔ Generated step z x ∧ Generated step z y := by
  constructor
  · rintro ⟨_, m, n, hx, hy, _⟩
    exact ⟨⟨m, hx⟩, ⟨n, hy⟩⟩
  · rintro ⟨⟨m, hx⟩, ⟨n, hy⟩⟩
    exact ⟨_, m, n, hx, hy, block_of_run step m z n⟩

theorem globally_available_iff {A : Type} (step : A → A) (z : A) :
    (∀ x y, ∃ v, LocalProduct step z x y v) ↔ ∀ x, Generated step z x := by
  constructor
  · intro h x
    exact ((localProduct_domain step z x z).mp (h x z)).1
  · intro h x y
    exact (localProduct_domain step z x y).mpr ⟨h x, h y⟩

theorem splice_left_stop : (v : Body) → splice .stop v = v
  | .stop => rfl
  | .next v => congrArg Body.next (splice_left_stop v)

theorem splice_next_left (u : Body) : (v : Body) →
    splice (.next u) v = .next (splice u v)
  | .stop => rfl
  | .next v => congrArg Body.next (splice_next_left u v)

theorem splice_comm (u : Body) : (v : Body) → splice u v = splice v u
  | .stop => (splice_left_stop u).symm
  | .next v => (congrArg Body.next (splice_comm u v)).trans (splice_next_left v u).symm

theorem splice_assoc (u v : Body) : (w : Body) →
    splice (splice u v) w = splice u (splice v w)
  | .stop => rfl
  | .next w => congrArg Body.next (splice_assoc u v w)

theorem product_next_left (u : Body) : (v : Body) →
    product (.next u) v = splice (product u v) v
  | .stop => rfl
  | .next v => by
    change splice (product (.next u) v) (.next u) =
      splice (splice (product u v) u) (.next v)
    rw [product_next_left u v]
    apply congrArg Body.next
    rw [splice_assoc, splice_assoc, splice_comm v u]

theorem product_comm (u : Body) : (v : Body) → product u v = product v u
  | .stop => by
    symm
    induction u with
    | stop => rfl
    | next u ih =>
      change splice (product .stop u) .stop = .stop
      rw [ih]
      rfl
  | .next v => by
    change splice (product u v) u = product (.next v) u
    rw [product_next_left, product_comm u v]

theorem run_comm {A : Type} (step : A → A) (m n : Body) (z : A) :
    run step m (run step n z) = run step n (run step m z) := by
  rw [← run_splice, ← run_splice, splice_comm n m]

theorem transfer_seed {A : Type} {step : A → A} {m m' : Body} {z : A}
    (h : run step m z = run step m' z) (k : Body) :
    run step m (run step k z) = run step m' (run step k z) := by
  rw [run_comm step m k z, run_comm step m' k z, h]

theorem product_left_seed {A : Type} {step : A → A} {m m' : Body} {z : A}
    (h : run step m z = run step m' z) :
    (n : Body) → run step (product m n) z = run step (product m' n) z
  | .stop => rfl
  | .next n => by
    change run step (splice (product m n) m) z =
      run step (splice (product m' n) m') z
    rw [run_splice, run_splice, product_left_seed h n]
    exact transfer_seed h (product m' n)

theorem product_seed {A : Type} {step : A → A} {m m' n n' : Body} {z : A}
    (hm : run step m z = run step m' z) (hn : run step n z = run step n' z) :
    run step (product m n) z = run step (product m' n') z := by
  calc
    _ = run step (product m' n) z := product_left_seed hm n
    _ = run step (product n m') z := congrArg (fun t => run step t z) (product_comm m' n)
    _ = run step (product n' m') z := product_left_seed hn m'
    _ = _ := congrArg (fun t => run step t z) (product_comm n' m')

theorem localProduct_unique {A : Type} {step : A → A} {z x y a b : A}
    (p : LocalProduct step z x y a) (q : LocalProduct step z x y b) :
    a = b := by
  rcases p with ⟨m, n, mx, ny, ma⟩
  rcases q with ⟨m', n', mx', ny', mb⟩
  exact (pass_readback (block_flatten ma)).symm.trans
    ((product_seed ((pass_readback mx).trans (pass_readback mx').symm)
       ((pass_readback ny).trans (pass_readback ny').symm)).trans
      (pass_readback (block_flatten mb)))


/-- No assumptions on states outside the designated orbit. -/
def Unaliased {A : Type} (step : A → A) (z : A) : Prop :=
  ∀ m n, run step m z = run step n z → m = n

theorem unaliased_iff_local_obstructions {A : Type} (step : A → A) (z : A) :
    Unaliased step z ↔
      (∀ x, Generated step z x → step x ≠ z) ∧
      (∀ x y, Generated step z x → Generated step z y → step x = step y → x = y) := by
  constructor
  · intro h
    constructor
    · intro x hx loop
      rcases hx with ⟨m, hm⟩
      have ht : Body.next m = Body.stop := h (.next m) .stop
        ((congrArg step (pass_readback hm)).trans loop)
      cases ht
    · intro x y hx hy ex
      rcases hx with ⟨m, hm⟩
      rcases hy with ⟨n, hn⟩
      have ht : Body.next m = Body.next n := h (.next m) (.next n)
        ((congrArg step (pass_readback hm)).trans (ex.trans
          (congrArg step (pass_readback hn)).symm))
      have hn' : m = n := Body.next.inj ht
      exact (pass_readback hm).symm.trans
        ((congrArg (fun t => run step t z) hn').trans (pass_readback hn))
  · intro ⟨hz, hi⟩ m
    induction m with
    | stop =>
      intro n hmn
      cases n with
      | stop => rfl
      | next n =>
        exact (hz (run step n z) ⟨n, pass_of_run step z n⟩ hmn.symm).elim
    | next m ih =>
      intro n hmn
      cases n with
      | stop =>
        exact (hz (run step m z) ⟨m, pass_of_run step z m⟩ hmn).elim
      | next n =>
        exact congrArg Body.next (ih n
          (hi (run step m z) (run step n z)
            ⟨m, pass_of_run step z m⟩ ⟨n, pass_of_run step z n⟩ hmn))

theorem identity_aliases_unit {A : Type} (z : A) :
    ¬ Unaliased (fun a : A => a) z := by
  intro h
  have bad : Body.stop = Body.next Body.stop := h .stop (.next .stop) rfl
  cases bad

theorem bool_identity_not_global :
    ¬ ∀ x y, ∃ v, LocalProduct (fun a : Bool => a) false x y v := by
  intro h
  have gen := (globally_available_iff (fun a : Bool => a) false).mp h true
  rcases gen with ⟨n, p⟩
  have stay : ∀ m, run (fun a : Bool => a) m false = false := by
    intro m
    induction m with
    | stop => rfl
    | next m ih => exact ih
  have bad : false = true := (stay n).symm.trans (pass_readback p)
  cases bad


end WitnessArithmetic

#print axioms WitnessArithmetic.block_iff
#print axioms WitnessArithmetic.localProduct_domain
#print axioms WitnessArithmetic.globally_available_iff

#print axioms WitnessArithmetic.localProduct_unique

#print axioms WitnessArithmetic.unaliased_iff_local_obstructions
#print axioms WitnessArithmetic.identity_aliases_unit
#print axioms WitnessArithmetic.bool_identity_not_global

namespace WitnessArithmetic

/-- A positive return to the root gives an explicit left inverse on the
    generated region. No additional induction is used after trace commutation. -/
theorem inverseOnOrbit_of_return {A : Type} {step : A → A} {z r : A}
    (hr : Generated step z r) (cycle : step r = z) :
    ∃ back : A → A, ∀ x, Generated step z x → back (step x) = x := by
  rcases hr with ⟨n,hn⟩
  refine ⟨run step n, ?_⟩
  intro x hx
  rcases hx with ⟨m,hm⟩
  have loop : run step (.next n) z = run step .stop z :=
    (congrArg step (pass_readback hn)).trans cycle
  have shift := run_comm step n (.next .stop) x
  change run step n (step x) = run step (.next n) x at shift
  rw [shift, ← pass_readback hm]
  exact transfer_seed loop m

theorem reachable_merge_excludes_return {A : Type} {step : A → A} {z x y : A}
    (hx : Generated step z x) (hy : Generated step z y)
    (distinct : x ≠ y) (merge : step x = step y) :
    ∀ r, Generated step z r → step r ≠ z := by
  intro r hr ret
  obtain ⟨back,h⟩ := inverseOnOrbit_of_return hr ret
  apply distinct
  calc
    x = back (step x) := (h x hx).symm
    _ = back (step y) := congrArg back merge
    _ = y := h y hy

#print axioms inverseOnOrbit_of_return
#print axioms reachable_merge_excludes_return
end WitnessArithmetic
