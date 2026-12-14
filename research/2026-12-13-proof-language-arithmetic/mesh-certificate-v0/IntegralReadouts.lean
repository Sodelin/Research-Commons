import UnitCauchy
import RelationalTail
import SignedOrderCore
set_option autoImplicit false
namespace IntegralReadouts
open ModulusZone TableSupply

def result {G : Value → Value → Prop} {n : Nat} {hn : 0<n}
    (t : ArbitraryTag.Table G (unitGrid n hn)) : Value :=
  ⟨CoordinateStocks.score (unitGrid n hn) t.val,
    Int.ofNat n*t.S, SignedOrderCore.mulPos (unitGrid n hn).stockPos t.pos⟩

-- This is a relation of every admitted table's output, not a sequence
-- chosen from those tables.
def outputs (G : Value → Value → Prop) : RelationalTail.Family :=
  fun n y => ∃ hn : 0<n, ∃ t : ArbitraryTag.Table G (unitGrid n hn),
    t.h=1 ∧ y=result t

theorem cofinal {G : Value → Value → Prop}
    (supply : ∀ x : Value, 0≤x.v → x.v≤x.d → ∃ y, G x y)
    (respect : ∀ x y z : Value, G x y → y.v*z.d=z.v*y.d → G x z) :
    RelationalTail.Supply (outputs G) := by
  intro n
  obtain ⟨t,h⟩ := exists_unit_table (n+1) (Nat.zero_lt_succ n) supply respect
  exact ⟨result t,n+1,Nat.le_succ n,Nat.zero_lt_succ n,t,h,rfl⟩

theorem cauchy {G : Value → Value → Prop} {L : Int}
    (lip : ArbitraryTag.Lip G L) : RelationalTail.Cauchy (outputs G) := by
  intro k hk
  let cut := (2*k*L).toNat+1
  refine ⟨cut,?_⟩
  intro x y hx hy bad
  obtain ⟨n,an,hn,A,ha,rfl⟩ := hx
  obtain ⟨m,am,hm,B,hb,rfl⟩ := hy
  have xfine : 2*k*L<Int.ofNat n := by
    change 2*k*L<(n:Int)
    unfold cut at an
    omega
  have yfine : 2*k*L<Int.ofNat m := by
    change 2*k*L<(m:Int)
    unfold cut at am
    omega
  have u := (UnitCauchy.uniform lip hk n m hn hm xfine yfine A B ha hb).2
  unfold RelationalTail.Sep result at bad
  dsimp only at u bad
  have e : Int.ofNat m*B.S*(Int.ofNat n*A.S)=(Int.ofNat n*Int.ofNat m)*(A.S*B.S) := by ac_rfl
  rw [e] at bad
  omega

-- A strict integral cut is defined by all sufficiently late tables.
-- Existence and locatedness need no selected sequence of tables.
theorem located {G : Value → Value → Prop} {L : Int} (lip : ArbitraryTag.Lip G L)
    (supply : ∀ x : Value, 0≤x.v → x.v≤x.d → ∃ y, G x y)
    (respect : ∀ x y z : Value, G x y → y.v*z.d=z.v*y.d → G x z)
    {p q : Value} (h : p.v*q.d<q.v*p.d) :
    RelationalTail.Lower (outputs G) p ∨ RelationalTail.Upper (outputs G) q :=
  RelationalTail.located (cofinal supply respect) (cauchy lip) h

theorem disjoint {G : Value → Value → Prop}
    (supply : ∀ x : Value, 0≤x.v → x.v≤x.d → ∃ y, G x y)
    (respect : ∀ x y z : Value, G x y → y.v*z.d=z.v*y.d → G x z)
    {p : Value} (l : RelationalTail.Lower (outputs G) p)
    (u : RelationalTail.Upper (outputs G) p) : False :=
  RelationalTail.disjoint (cofinal supply respect) l u

#print axioms result
#print axioms outputs
#print axioms disjoint
#print axioms cofinal
#print axioms cauchy
#print axioms located
end IntegralReadouts
