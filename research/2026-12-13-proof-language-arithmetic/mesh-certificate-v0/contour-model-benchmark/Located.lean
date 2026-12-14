import Strict
set_option autoImplicit false
namespace Strict

structure RatProbe where
  a : Int
  b : Int
  pos : 0 < b

instance : LT RatProbe := ⟨fun p q => p.a*q.b < q.a*p.b⟩

def scalar : BandNames.Family RatProbe Band :=
  ⟨fun z => ⟨z.L,z.D,z.pos⟩,fun z => ⟨z.U,z.D,z.pos⟩⟩

theorem anchors (p : RatProbe) :
    ((Lower Sq p.a p.b ↔ BandNames.Lower scalar p) ∧
     (Upper Sq p.a p.b ↔ BandNames.Upper scalar p)) ∧
    ((Lower Arc p.a p.b ↔ BandNames.Lower scalar p) ∧
     (Upper Arc p.a p.b ↔ BandNames.Upper scalar p)) := by
  have l : SL p.a p.b ↔ BandNames.Lower scalar p := by
    change (∃ z : Band, p.a*z.D < p.b*z.L) ↔ (∃ z : Band, p.a*z.D<z.L*p.b)
    simp only [Int.mul_comm p.b]
  have u : SU p.a p.b ↔ BandNames.Upper scalar p := by
    change (∃ z : Band, p.b*z.U < p.a*z.D) ↔ (∃ z : Band, z.U*p.b<p.a*z.D)
    simp only [Int.mul_comm p.b]
  obtain ⟨⟨x,y⟩,⟨w,t⟩⟩ := endpoint_names p.a p.b p.pos
  exact ⟨⟨x.trans l,y.trans u⟩,⟨w.trans l,t.trans u⟩⟩

theorem located : BandNames.Located scalar := by
  intro p q pq
  change p.a*q.b<q.a*p.b at pq
  have k := Int.mul_pos p.pos q.pos
  obtain ⟨v,r,h⟩ := arc_sup _ k
  obtain ⟨_,z,_,_,t⟩ := arc_sound _ v r k h
  if l : p.a*z.D<z.L*p.b then exact Or.inl ⟨z,l⟩
  else
    refine Or.inr ⟨z,?_⟩
    change z.U*q.b<q.a*z.D
    apply Int.lt_of_not_ge
    intro u
    have L := Int.mul_le_mul_of_nonneg_right (Int.le_of_not_gt l) (Int.le_of_lt q.pos)
    have U := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt p.pos)
    have f := Int.mul_le_mul_of_nonneg_right (show 1≤q.a*p.b-p.a*q.b by omega) (Int.le_of_lt z.pos)
    simp only [Int.one_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at f L U t
    omega

theorem apart (p : RatProbe) (x : BandNames.Lower scalar p) (y : BandNames.Upper scalar p) : False := by
  obtain ⟨z,l⟩ := x
  obtain ⟨w,u⟩ := y
  change p.a*z.D < z.L*p.b at l
  change w.U*p.b < p.a*w.D at u
  have L := Int.mul_lt_mul_of_pos_right l w.pos
  have U := Int.mul_lt_mul_of_pos_right u z.pos
  have W := Int.mul_le_mul_of_nonneg_right (cross z w) (Int.le_of_lt p.pos)
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at L U W
  omega

#print axioms anchors
#print axioms located
#print axioms apart
end Strict
