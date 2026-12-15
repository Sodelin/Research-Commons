import TurnRunCursor
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {n i j t h d m : Nat} {F : Nat → Vertex} {k : Int}
variable {A S : Type}

-- A node stores an absolute cut position. A lookup computes no powers,
-- widths, list indices, or earlier versions of a store.
inductive Bank (A : Type) : Nat → Type where
  | tip : A → Bank A 0
  | fork {h} : Nat → Bank A h → Bank A h → Bank A (h+1)

def fetch : {h : Nat} → Bank A h → Nat → A × Nat
  | _,.tip v,_ => (v,0)
  | _,.fork cut l r,i =>
    let b := if i<cut then fetch l i else fetch r i
    (b.1,b.2+1)

theorem steps (b : Bank A h) (i : Nat) : (fetch b i).2=h := by
  induction b with
  | tip => rfl
  | fork a l r p q =>
    rw [fetch]
    dsimp only
    split
    · rw [p]
    rw [q]

structure Fill (A S : Type) (h : Nat) where
  bank : Bank A h
  stop : Nat
  state : S
  calls : Nat
  forks : Nat

-- At every real leaf execute one supplier transition. Padding only
-- increments the absolute cursor, never calls the supplier.
def fill (N : Nat) (pad : A) (step : Nat → S → A × S) :
    (h : Nat) → Nat → S → Fill A S h
  | 0,i,s =>
    if i<N then
      let v := step i s
      ⟨.tip v.1,i+1,v.2,1,0⟩
    else ⟨.tip pad,i+1,s,0,0⟩
  | h+1,i,s =>
    let l := fill N pad step h i s
    let r := fill N pad step h l.stop l.state
    ⟨.fork l.stop l.bank r.bank,r.stop,r.state,l.calls+r.calls,l.forks+1+r.forks⟩

private def clip (N i : Nat) := if i<N then i else N

private theorem idle (p : n≤i) : clip n i=n :=
  if_neg (Nat.not_lt_of_ge p)

private theorem awake (p : i≤n) : clip n i=i := by
  rcases Nat.eq_or_lt_of_le p with rfl|q
  · exact idle (Nat.le_refl _)
  exact if_pos q

structure Spec (n : Nat) (a : Nat → A) (s : Nat → S) (i h : Nat) (z : Fill A S h) : Prop where
  stop : z.stop=i+2^h
  calls : clip n i + z.calls=clip n z.stop
  forks : z.forks=width h
  state : z.state=s (clip n z.stop)
  get : ∀ j, i≤j → j<z.stop → j<n → (fetch z.bank j).1=a j

theorem layout (a : Nat → A) (s : Nat → S) (pad : A) (step : Nat → S → A × S)
    (law : ∀ i, i<n → step i (s i)=(a i,s (i+1))) (i h : Nat) :
    Spec n a s i h (fill n pad step h i (s (clip n i))) := by
  induction h generalizing i with
  | zero =>
    rw [fill]
    split
    next u =>
      rw [awake (Nat.le_of_lt u),law i u]
      refine ⟨rfl,?_,rfl,?_,?_⟩
      · dsimp only;rw [awake (Nat.le_of_lt u),awake u]
      · dsimp only;rw [awake u]
      intro j p q _
      exact congrArg a (Nat.le_antisymm p (Nat.le_of_lt_succ q))
    next u =>
      have z := Nat.le_of_not_lt u
      refine ⟨rfl,?_,rfl,?_,?_⟩
      · dsimp only;rw [idle z,idle (Nat.le_succ_of_le z),Nat.add_zero]
      · dsimp only;rw [idle z,idle (Nat.le_succ_of_le z)]
      intro j p _ q
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans z p) q)
  | succ h ih =>
    let l := fill n pad step h i (s (clip n i))
    have p : Spec n a s i h l := ih i
    let r := fill n pad step h l.stop l.state
    have q : Spec n a s l.stop h r := by
      unfold r;rw [p.state];exact ih l.stop
    change Spec n a s i (h+1)
      ⟨.fork l.stop l.bank r.bank,r.stop,r.state,l.calls+r.calls,l.forks+1+r.forks⟩
    refine ⟨?_,?_,?_,q.state,?_⟩
    · dsimp only;rw [q.stop,p.stop,Nat.pow_succ,Nat.mul_two,Nat.add_assoc]
    · dsimp only;rw [←Nat.add_assoc,p.calls,q.calls]
    · dsimp only;rw [p.forks,q.forks,width]
    intro j u v e
    dsimp only
    rw [fetch]
    dsimp only
    split
    next f => exact p.get j u f e
    next f => exact q.get j (Nat.le_of_not_lt f) v e

theorem complete (a : Nat → A) (s : Nat → S) (pad : A) (step : Nat → S → A × S)
    (law : ∀ i, i<n → step i (s i)=(a i,s (i+1))) (u : n≤2^h) :
    let z := fill n pad step h 0 (s 0)
    z.calls=n ∧ z.forks=width h ∧ z.state=s n ∧
    ∀ j, j<n → fetch z.bank j=(a j,h) := by
  obtain ⟨p,q,r,v,e⟩ := layout a s pad step law 0 h
  rw [awake (Nat.zero_le _),Nat.zero_add] at p
  rw [awake (Nat.zero_le _),Nat.zero_add,p,idle u] at q
  rw [awake (Nat.zero_le _)] at r e
  rw [awake (Nat.zero_le _),p,idle u] at v
  refine ⟨q,r,v,?_⟩
  intro j l
  exact Prod.ext (e j (Nat.zero_le _) (p.symm ▸ Nat.lt_of_lt_of_le l u) l) (steps _ _)

#print axioms steps
#print axioms layout
#print axioms complete
end TurnFlux.Pivot.Batch.Address
