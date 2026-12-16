set_option autoImplicit false
namespace TurnAlias0512

def act {X : Type} (q : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => q (act q n x)

theorem actAdd {X : Type} (q : X → X) (m n : Nat) (x : X) :
    act q (m+n) x = act q n (act q m x) := by
  induction n with
  | zero => rfl
  | succ k hk =>
    change q (act q (m+k) x) = q (act q k (act q m x))
    exact congrArg q hk

def samples {X : Type} (q : X → X) (n m : Nat) : Prop :=
  ∀ k x, act q (k*n) x = act q (k*m) x

theorem sampleOneIsExact {X : Type} (q : X → X) (n m : Nat) :
    samples q n m ↔ ∀ x, act q n x = act q m x := by
  constructor
  · intro h x
    have t := h 1 x
    rw [Nat.one_mul, Nat.one_mul] at t
    exact t
  · intro h k
    induction k with
    | zero =>
      intro x
      rw [Nat.zero_mul, Nat.zero_mul]
    | succ k hk =>
      intro x
      rw [Nat.succ_mul, Nat.succ_mul, actAdd, actAdd, hk x, h]

theorem fullTurnInvisible {X : Type} (q : X → X) (p n : Nat)
    (close : ∀ x, act q p x = x) : samples q n (n+p) := by
  apply (sampleOneIsExact q n (n+p)).mpr
  intro x
  rw [actAdd, close]

theorem exactAlias {X : Type} (q : X → X) (p n m : Nat)
    (recover : ∀ a x, act q a x = act q (a%p) x)
    (separate : ∀ i j, i<p → j<p → (∀ x, act q i x = act q j x) → i=j)
    (pos : 0<p) :
    samples q n m ↔ n%p=m%p := by
  constructor
  · intro checks
    have h := (sampleOneIsExact q n m).mp checks
    apply separate _ _ (Nat.mod_lt n pos) (Nat.mod_lt m pos)
    intro x
    exact (recover n x).symm.trans ((h x).trans (recover m x))
  · intro h
    apply (sampleOneIsExact q n m).mpr
    intro x
    exact (recover n x).trans ((congrArg (fun i => act q i x) h).trans (recover m x).symm)

theorem cyclesClose {X : Type} (q : X → X) (p : Nat)
    (close : ∀ x, act q p x = x) (k : Nat) (x : X) : act q (k*p) x = x := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k hk => rw [Nat.succ_mul, actAdd, close, hk]

theorem reducePhase {X : Type} (q : X → X) (p : Nat)
    (close : ∀ x, act q p x = x) (a : Nat) (x : X) :
    act q a x = act q (a%p) x := by
  conv => lhs; rw [← Nat.mod_add_div a p]
  rw [Nat.mul_comm p (a/p), actAdd, cyclesClose q p close]

theorem exactAliasOfClosure {X : Type} (q : X → X) (p n m : Nat)
    (close : ∀ x, act q p x = x)
    (separate : ∀ i j, i<p → j<p → (∀ x, act q i x = act q j x) → i=j)
    (pos : 0<p) :
    samples q n m ↔ n%p=m%p :=
  exactAlias q p n m (reducePhase q p close) separate pos

theorem productFrequency {X A : Type} (q : X → X) (u : A → A) (probe : X → X → A)
    (leftWeight : ∀ x y, probe (q x) y = u (probe x y))
    (rightWeight : ∀ x y, probe x (q y) = u (probe x y))
    (m n : Nat) (x y : X) :
    probe (act q m x) (act q n y) = act u (m+n) (probe x y) := by
  have left : ∀ j, probe (act q j x) y = act u j (probe x y) := by
    intro j
    induction j with
    | zero => rfl
    | succ j h =>
      change probe (q (act q j x)) y = u (act u j (probe x y))
      rw [leftWeight, h]
  have right : ∀ j a, probe a (act q j y) = act u j (probe a y) := by
    intro j
    induction j with
    | zero => intro a; rfl
    | succ j h =>
      intro a
      change probe a (q (act q j y)) = u (act u j (probe a y))
      rw [rightWeight, h]
  rw [right, left, actAdd]

theorem discreteSamplesCannotRecoverFrequency {X : Type} (q : X → X) (p : Nat)
    (pos : 0<p) (close : ∀ x, act q p x = x) :
    ¬ ∃ decode : (Nat → X → X) → Nat,
       (∀ n, decode (fun k x => act q (k*n) x) = n) := by
  rintro ⟨decode, h⟩
  have same : (fun k x => act q (k*0) x) = (fun k x => act q (k*p) x) := by
    funext k x
    rw [Nat.mul_zero]
    exact (cyclesClose q p close k x).symm
  have id := congrArg decode same
  rw [h 0, h p] at id
  rw [← id] at pos
  exact Nat.lt_irrefl 0 pos

theorem readoutExtensionalityNecessary {X : Type} (q : X → X) (p : Nat)
    (pos : 0<p) (close : ∀ x, act q p x = x) :
    ¬ (∀ n m, samples q n m → n=m) := by
  intro h
  have a := fullTurnInvisible q p 0 close
  rw [Nat.zero_add] at a
  have impossible := h 0 p a
  rw [← impossible] at pos
  exact Nat.lt_irrefl 0 pos


-- Computational residues: no appeal to the library's modulo specification.
def decompose (p : Nat) (pos : 0<p) : (n : Nat) → {v : Nat × Nat // n = v.1 + v.2*p ∧ v.1<p}
  | 0 => ⟨(0,0), by change 0 = 0 + 0*p; rw [Nat.zero_mul], pos⟩
  | n+1 => by
    obtain ⟨⟨r,k⟩, hn, hr⟩ := decompose p pos n
    change n = r + k*p at hn
    change r<p at hr
    by_cases hf : r+1<p
    · refine ⟨(r+1,k), ?_, hf⟩
      change n+1 = (r+1)+k*p
      rw [hn, Nat.add_right_comm]
    · have hit : r+1=p := Nat.le_antisymm hr (Nat.le_of_not_gt hf)
      refine ⟨(0,k+1), ?_, pos⟩
      change n+1 = 0+(k+1)*p
      rw [hn, Nat.add_right_comm, hit, Nat.zero_add, Nat.succ_mul, Nat.add_comm p]

def residue (p : Nat) (pos : 0<p) (n : Nat) : Nat :=
  (decompose p pos n).val.1

theorem reducePhaseDirect {X : Type} (q : X → X) (p : Nat) (pos : 0<p)
    (close : ∀ x, act q p x = x) (n : Nat) (x : X) :
    act q n x = act q (residue p pos n) x := by
  have a := (decompose p pos n).property.1
  conv => lhs; rw [a]
  rw [actAdd, cyclesClose q p close]
  rfl

theorem directExactAlias {X : Type} (q : X → X) (p n m : Nat) (pos : 0<p)
    (close : ∀ x, act q p x = x)
    (separate : ∀ i j, i<p → j<p → (∀ x, act q i x = act q j x) → i=j) :
    samples q n m ↔ residue p pos n=residue p pos m := by
  constructor
  · intro h
    apply separate _ _ (decompose p pos n).property.2 (decompose p pos m).property.2
    intro x
    exact (reducePhaseDirect q p pos close n x).symm.trans
      (((sampleOneIsExact q n m).mp h x).trans (reducePhaseDirect q p pos close m x))
  · intro h
    apply (sampleOneIsExact q n m).mpr
    intro x
    rw [reducePhaseDirect q p pos close n x, reducePhaseDirect q p pos close m x, h]

#print axioms decompose
#print axioms directExactAlias

#print axioms readoutExtensionalityNecessary
#print axioms exactAliasOfClosure
#print axioms productFrequency
#print axioms discreteSamplesCannotRecoverFrequency
end TurnAlias0512

