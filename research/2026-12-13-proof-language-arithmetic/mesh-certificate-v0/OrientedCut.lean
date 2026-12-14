import FixedSorted
set_option autoImplicit false
namespace OrientedCut
open ModulusZone RelationalTail SignedOrderCore PairArithmetic

def neg (x : Value) : Value := ⟨-x.v,x.d,x.pos⟩
def reverse (F : Family) : Family := fun n x => ∃ y, F n y ∧ x=neg y

theorem involution (x : Value) : neg (neg x)=x := by
  cases x
  unfold neg
  rw [Int.neg_neg]

theorem reflected {k : Int} {x y : Value} : RelationalTail.Sep k (neg y) (neg x) ↔ RelationalTail.Sep k x y := by
  unfold RelationalTail.Sep neg
  dsimp only
  rw [timesComm y.d x.d,timesComm (-x.v) y.d,timesComm (-y.v) x.d,
    timesNeg,timesNeg,timesComm y.d x.v,timesComm x.d y.v]
  rw [show - (x.v*y.d) - - (y.v*x.d)=y.v*x.d-x.v*y.d by
    rw [Int.sub_eq_add_neg,Int.neg_neg,comm,←Int.sub_eq_add_neg]]

theorem late {F : Family} {n : Nat} {x : Value} :
    Late (reverse F) n x ↔ ∃ y, Late F n y ∧ x=neg y := by
  constructor
  · rintro ⟨i,l,y,h,rfl⟩
    exact ⟨y,⟨i,l,h⟩,rfl⟩
  · rintro ⟨y,⟨i,l,h⟩,rfl⟩
    exact ⟨i,l,y,h,rfl⟩

theorem lower {F : Family} {p : Value} :
    Lower (reverse F) (neg p) ↔ Upper F p := by
  constructor
  · rintro ⟨k,hk,n,t⟩
    exact ⟨k,hk,n,fun y h => reflected.mp (t _ (late.mpr ⟨y,h,rfl⟩))⟩
  · rintro ⟨k,hk,n,t⟩
    refine ⟨k,hk,n,?_⟩
    intro y h
    obtain ⟨z,ltw,rfl⟩ := late.mp h
    exact reflected.mpr (t z ltw)

theorem upper {F : Family} {p : Value} :
    Upper (reverse F) (neg p) ↔ Lower F p := by
  constructor
  · rintro ⟨k,hk,n,t⟩
    exact ⟨k,hk,n,fun y h => reflected.mp (t _ (late.mpr ⟨y,h,rfl⟩))⟩
  · rintro ⟨k,hk,n,t⟩
    refine ⟨k,hk,n,?_⟩
    intro y h
    obtain ⟨z,ltw,rfl⟩ := late.mp h
    exact reflected.mpr (t z ltw)

theorem supply {F : Family} (s : Supply F) : Supply (reverse F) :=
  fun n => let ⟨x,h⟩ := s n; ⟨neg x,late.mpr ⟨x,h,rfl⟩⟩

theorem cauchy {F : Family} (c : Cauchy F) : Cauchy (reverse F) := by
  intro k hk
  obtain ⟨n,t⟩ := c k hk
  refine ⟨n,?_⟩
  intro x y a b h
  obtain ⟨u,l,rfl⟩ := late.mp a
  obtain ⟨v,r,rfl⟩ := late.mp b
  exact t v u r l (reflected.mp h)

#print axioms involution
#print axioms reflected
#print axioms lower
#print axioms upper
#print axioms supply
#print axioms cauchy
end OrientedCut
