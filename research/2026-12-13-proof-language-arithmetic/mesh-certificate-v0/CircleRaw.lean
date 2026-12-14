import CircleAddress
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open SimplePole (imag)
open RelationalTail (Lower Upper)
open CutAudit (lt)
open EndpointMotion (add)
variable {A B : Address} {x y l q : Value} {i j : Nat}

-- Quadrant first, then local slope b/(d+a), using integer products only.
def InOrder (A B : Address) :=
  A.i<B.i ∨ (A.i=B.i ∧ A.b*(B.d+B.a)≤B.b*(A.d+A.a))

inductive RawPolygon : Address → Address → Value → Prop where
  | edge {A B l} : InOrder A B → Bottom A.raw B.raw l → RawPolygon A B l
  | join {A B C l r} : RawPolygon A B l → RawPolygon B C r → RawPolygon A C (add l r)

def RawBelow (q : Value) :=
  ∃ A B l r, RawPolygon A B l ∧ Bottom B.raw A.raw r ∧ le (score q) (add l r)

theorem translate (h : RawPolygon A B l) : Polygon A.i A.t B.i B.t l := by
  induction h with
  | @edge A B l p d =>
    obtain ⟨_,a,b,e⟩ := decode A
    obtain ⟨_,c,g,f⟩ := decode B
    exact .edge (route_of ⟨a,b⟩ ⟨c,g⟩ p) (raw_credit e f d)
  | join _ _ a b => exact .join a b

theorem into_turn (h : RawBelow q) : TurnBelow q := by
  obtain ⟨A,B,l,r,f,g,t⟩ := h
  obtain ⟨_,a,b,e⟩ := decode A
  obtain ⟨_,c,d,k⟩ := decode B
  have z : le (atom 0) (atom 1) := weak (positive 0)
  have u : Before 0 (atom 0) A.i A.t := by
    by_cases w : A.i=0
    · exact .inr ⟨w.symm,a⟩
    exact .inl (Nat.pos_of_ne_zero w)
  have v : Before B.i B.t 3 (atom 1) := by
    by_cases w : B.i=3
    · exact .inr ⟨w,d⟩
    exact .inl (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ B.quad) w)
  exact ⟨_,_,_,_,_,_,route_of ⟨refl _,z⟩ ⟨a,b⟩ u, translate f,
    route_of ⟨c,d⟩ ⟨z,refl _⟩ v,raw_credit k e g,t⟩

private theorem route (h : Polygon i x j y l) : Route i x j y := by
  induction h with
  | edge a _ => exact a
  | join _ _ p q => exact .join p q

private theorem indices (f : Route i x j y) : i≤j := by
  rcases (ordered_route f).2.2 with h|⟨rfl,_⟩
  · exact Nat.le_of_lt h
  exact Nat.le_refl _

theorem lift (h : Polygon i x j y l) (a : Code i x A) (b : Code j y B) :
    RawPolygon A B l := by
  induction h generalizing A B with
  | edge r d =>
    apply RawPolygon.edge
    · change Before A.i A.t B.i B.t
      rw [a.1,b.1]
      rcases (ordered_route r).2.2 with h|⟨e,f⟩
      · exact .inl h
      exact .inr ⟨e,GaugeReplay.carryLe a.2.2.symm b.2.2.symm f⟩
    rw [a.2.1,b.2.1]
    exact d
  | join _ r p q =>
    have k := route r
    have z := b.1 ▸ B.quad
    obtain ⟨C,t⟩ := canonical (Nat.lt_of_le_of_lt (indices k) z) (ordered_route k).1
    exact .join (p a t) (q t b)

theorem raw_equiv (q : Value) : RawBelow q ↔ TurnBelow q := by
  refine ⟨into_turn,?_⟩
  rintro ⟨i,x,j,y,l,r,p,t,f,g,m⟩
  have z := Nat.lt_succ_of_le (indices f)
  obtain ⟨A,a⟩ := canonical (Nat.lt_of_le_of_lt (indices (route t)) z) (ordered_route p).2.1
  obtain ⟨B,b⟩ := canonical z (ordered_route f).1
  exact ⟨_,_,l,r,lift t a b,by rw [a.2.1,b.2.1]; exact g,m⟩

theorem raw_lower (p : Value) :
    Lower imag p ↔ ∃ q, RawBelow q ∧ lt p q := by
  apply (polygon_supremum p).trans
  exact ⟨fun ⟨q,g,h⟩ => ⟨q,(raw_equiv q).mpr g,h⟩,
    fun ⟨q,g,h⟩ => ⟨q,(raw_equiv q).mp g,h⟩⟩

theorem raw_upper (p : Value) :
    Upper imag p ↔ ∃ u, lt u p ∧ ∀ q, RawBelow q → le q u := by
  apply (polygon_upper p).trans
  exact ⟨fun ⟨u,g,h⟩ => ⟨u,g,fun q e => h q ((raw_equiv q).mp e)⟩,
    fun ⟨u,g,h⟩ => ⟨u,g,fun q e => h q ((raw_equiv q).mpr e)⟩⟩

#print axioms translate
#print axioms into_turn
#print axioms lift
#print axioms raw_equiv
#print axioms raw_lower
#print axioms raw_upper
end CircleChart
