import TableSupply

set_option autoImplicit false
namespace GraphAudit
open ModulusZone CoordinateStocks ArbitraryTag SignedOrderCore PairArithmetic

def G (x y : Value) : Prop :=
  y.v = 0 ∧ y.d = if 2*x.v < x.d then 1 else 2

theorem exists_unique (x : Value) : ∃ y, G x y ∧ ∀ z, G x z → y=z := by
  let d : Int := if 2*x.v < x.d then 1 else 2
  have pos : 0<d := by unfold d; split <;> decide
  refine ⟨⟨0,d,pos⟩,⟨rfl,rfl⟩,?_⟩
  rintro ⟨v,b,h⟩ ⟨e,r⟩
  change v=0 at e
  change b=d at r
  subst v b
  rfl

theorem lip : Lip G 0 := by
  intro x y u v h g H _ _
  rw [h.1,g.1,PairArithmetic.zeroTimes,PairArithmetic.zeroTimes,PairArithmetic.diag,Int.mul_zero,PairArithmetic.zeroTimes,Int.mul_zero]
  exact SignedOrderCore.refl _

def thirds : Native := TableSupply.unitGrid 3 (by decide)

theorem missing : ¬ Nonempty (Table G thirds) := by
  rintro ⟨t⟩
  have l : t.tag 0 ≤ 1 := (t.inside 0 (by decide)).2
  have r : 2 ≤ t.tag 2 := (t.inside 2 (by decide)).1
  have a : t.S = if 2*t.tag 0 < 3 then 1 else 2 := (t.valid 0 (by decide)).2
  have b : t.S = if 2*t.tag 2 < 3 then 1 else 2 := (t.valid 2 (by decide)).2
  rw [if_pos (weakStrict (SignedOrderCore.scale (show (0:Int)<2 by decide) l) (by decide))] at a
  rw [if_neg (noLt (tri (by decide) (SignedOrderCore.scale (show (0:Int)<2 by decide) r)))] at b
  exact (by decide : (1:Int)≠2) (a.symm.trans b)
#print axioms exists_unique
#print axioms lip
#print axioms missing
end GraphAudit
