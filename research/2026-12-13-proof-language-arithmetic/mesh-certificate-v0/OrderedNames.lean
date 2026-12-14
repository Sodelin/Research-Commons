import RelationalTail
set_option autoImplicit false
namespace OrderedNames
open ModulusZone RelationalTail SignedOrderCore PairArithmetic

private theorem trans {x y z : Value}
    (p : x.v*y.d<y.v*x.d) (q : y.v*z.d<z.v*y.d) : x.v*z.d<z.v*x.d := by
  have f := ltScale z.pos p
  have g := ltScale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,
      switch z.d y.v,timesComm z.d x.d,switch y.v x.d] at f
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at g
  exact ltUnscale y.pos (weakStrict (weak f) g)

theorem eventually_ordered {A B : Family} {p : Value} (u : Upper A p) (l : Lower B p) :
    ∃ N, ∀ a b, Late A N a → Late B N b → a.v*b.d<b.v*a.d := by
  obtain ⟨k,hk,n,first⟩ := u
  obtain ⟨j,hj,m,last⟩ := l
  refine ⟨n+m,fun a b x y => ?_⟩
  exact trans (RelationalTail.pos hk (first a (lower_cutoff (Nat.le_add_right _ _) x)))
    (RelationalTail.pos hj (last b (lower_cutoff (Nat.le_add_left _ _) y)))

theorem ordered_pairs_supply {A B : Family} {p : Value}
    (sa : Supply A) (sb : Supply B) (u : Upper A p) (l : Lower B p) :
    ∀ n, ∃ a b, Late A n a ∧ Late B n b ∧ a.v*b.d<b.v*a.d := by
  obtain ⟨N,o⟩ := eventually_ordered u l
  intro n
  obtain ⟨a,ha⟩ := sa (n+N)
  obtain ⟨b,hb⟩ := sb (n+N)
  exact ⟨a,b,lower_cutoff (Nat.le_add_right _ _) ha,lower_cutoff (Nat.le_add_right _ _) hb,
    o a b (lower_cutoff (Nat.le_add_left _ _) ha) (lower_cutoff (Nat.le_add_left _ _) hb)⟩

#print axioms eventually_ordered
#print axioms ordered_pairs_supply
end OrderedNames
