import UnitCauchy
import RelationalTail
import SignedOrderCore
set_option autoImplicit false
namespace IntegralReadouts
open ModulusZone TableSupply PairArithmetic SignedOrderCore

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

private theorem castLe {a b : Nat} (h : a≤b) : Int.ofNat a ≤ Int.ofNat b := by
  have p : Int.ofNat a + Int.ofNat (b-a) = Int.ofNat b := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat b - Int.ofNat a)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem beyond (x : Int) {n : Nat} (h : x.toNat+1≤n) : x<Int.ofNat n := by
  cases x with
  | ofNat m => exact castLe (show m+1≤n from h)
  | negSucc m =>
    have q : Int.negSucc m<0 := by
      apply (gap _ _).mpr
      rw [Int.sub_eq_add_neg,comm,Int.add_zero]
      exact positive m
    exact tri (show Int.negSucc m+1≤0 from q) (castLe (Nat.zero_le n))

theorem cauchy {G : Value → Value → Prop} {L : Int}
    (lip : ArbitraryTag.Lip G L) : RelationalTail.Cauchy (outputs G) := by
  intro k hk
  let cut := (2*k*L).toNat+1
  refine ⟨cut,?_⟩
  intro x y hx hy bad
  obtain ⟨n,an,hn,A,ha,rfl⟩ := hx
  obtain ⟨m,am,hm,B,hb,rfl⟩ := hy
  have xfine : 2*k*L<Int.ofNat n := beyond _ an
  have yfine : 2*k*L<Int.ofNat m := beyond _ am
  have u := (UnitCauchy.uniform lip hk n m hn hm xfine yfine A B ha hb).2
  unfold RelationalTail.Sep result at bad
  dsimp only at u bad
  have e : Int.ofNat m*B.S*(Int.ofNat n*A.S)=(Int.ofNat n*Int.ofNat m)*(A.S*B.S) := by
    rw [timesComm (Int.ofNat m*B.S),slide,switch A.S,←slide (Int.ofNat n) (Int.ofNat m)]
  rw [e] at bad
  exact noLt bad u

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
