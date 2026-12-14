import SortedMovingCut
import RationalAnchor
set_option autoImplicit false
namespace ZeroCollapse
open ModulusZone SignedOrderCore PairArithmetic RelationalTail WindowAddition
open AdjacentSplice (delta)
open WindowSlope (le Band area)
open MovingWindow (Regular atom witness)
open NamedGraph (Agree constant)
open OrderedNames (Available low high readout)

variable {G : Value → Value → Prop} {D : Value → Prop} {M k : Int}
variable {a b x : Value} {A B U : Family} {F : MovingNames.Surface}

def Bounded (D : Value → Prop) (G : Value → Value → Prop) (M : Int) :=
  ∀ a b, D a → D b → le a b → Band G a b (atom (-M)) (atom M)

-- No common or even eventual raw mesh is required: a certified report
-- must simply be an actual reading somewhere on its own interval.
def Actual (G : Value → Value → Prop) (F : MovingNames.Surface) :=
  ∀ a b n x, F a b n x → ∃ i, window G a b i x

theorem actual_witness (G : Value → Value → Prop) : Actual G (witness G) := by
  rintro a b n x ⟨_,⟨i,_,w⟩,_⟩
  exact ⟨i,w⟩

theorem actual_raw (G : Value → Value → Prop) : Actual G (window G) :=
  fun _ _ n _ h => ⟨n,h⟩

private theorem one (x : Int) : x*1=x := by rw [timesComm,Int.one_mul]

private theorem bound (hk : 0<k) (ab : le a b)
    (h : ¬Sep (NamedGraph.request k M) a b)
    (g : le (area a b (atom (-M))) x) (f : le x (area a b (atom M))) :
    k*x.v<x.d ∧ k*(-x.v)<x.d := by
  have p := mulPos b.pos a.pos
  have n : k*M*delta b a<b.d*a.d := by
    by_cases e : k*M*delta b a<b.d*a.d
    · exact e
    have m := order e
    rw [timesComm b.d] at m
    have t := orderJoin ab (refl (-(a.v*b.d)))
    rw [inverse] at t
    have c : k*M≤NamedGraph.request k M := by
      unfold NamedGraph.request
      split
      · exact refl _
      · next l => exact tri (order l) (weak (positive 0))
    by_cases z : 0<delta b a
    · exact False.elim (h (tri m (rightScale z c)))
    rw [anti (order z) t,Int.mul_zero] at m
    exact False.elim (noLt m (mulPos a.pos b.pos))
  have z := ltScale x.pos n
  rw [slide k M,switch x.d k,timesComm M (delta b a),timesComm x.d (delta b a*M)] at z
  dsimp only [le,area,atom] at g f
  rw [one] at g f
  have t := negOrder g
  rw [timesNeg, timesComm (-_),timesNeg, Int.neg_neg,timesComm x.d (delta b a*M),
      timesComm x.v,←timesNeg] at t
  rw [timesComm x.v] at f
  rw [timesComm x.d (b.d*a.d)] at z
  have v := scale hk f
  have w := scale hk t
  rw [switch k (b.d*a.d)] at v w
  exact ⟨ltUnscale p (weakStrict v z),ltUnscale p (weakStrict w z)⟩

private theorem opposite (ab : Agree A B) : Agree B A := ⟨ab.2,ab.1⟩

-- When the limiting endpoints coincide, the observed widths may all be
-- strictly positive. Their smallness alone controls every tagged table.
theorem vanishes (d : Bounded D G M) (u : Actual G F)
    (sa : Supply A) (sb : Supply B) (ab : Agree A B) (hk : 0<k) :
    ∃ n, ∀ x, Late (readout D F A B) n x → k*x.v<x.d ∧ k*(-x.v)<x.d := by
  have ca := (NamedGraph.trans sb ab (opposite ab)).1
  have cb := (NamedGraph.trans sa (opposite ab) ab).1
  have l := OrderedNames.low_same ca ab.1
  have r := OrderedNames.high_same cb ab.1
  have h := NamedGraph.trans sa (NamedGraph.trans sb r (opposite ab)) (opposite l)
  obtain ⟨n,t⟩ := h.1 _ (NamedGraph.request_pos k M)
  refine ⟨n,?_⟩
  rintro x ⟨i,ni,a,b,la,hb,_,_,da,db,ord,w⟩
  obtain ⟨_,y⟩ := u _ _ _ _ w
  obtain ⟨j,z⟩ := WindowSlope.band (d a b da db ord) y
  exact bound hk ord (t b a (lower_cutoff ni hb) (lower_cutoff ni la)) j z


theorem agrees_zero (d : Bounded D G M) (u : Actual G F)
    (sa : Supply A) (sb : Supply B) (ab : Agree A B) :
    Agree (readout D F A B) (constant (atom 0)) := by
  constructor
  · intro k hk
    obtain ⟨n,h⟩ := vanishes d u sa sb ab hk
    refine ⟨n,?_⟩
    rintro x y hx ⟨_,_,e⟩ bad
    change y=atom 0 at e
    subst y
    change 1*x.d ≤ k*(x.v*1-0*x.d) at bad
    rw [Int.one_mul,one,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero] at bad
    exact noLt bad (h x hx).1
  · intro k hk
    obtain ⟨n,h⟩ := vanishes d u sa sb ab hk
    refine ⟨n,?_⟩
    rintro x y ⟨_,_,e⟩ hy bad
    change x=atom 0 at e
    subst x
    change y.d*1 ≤ k*(0*y.d-y.v*1) at bad
    rw [one,zeroTimes,one,Int.sub_eq_add_neg,comm 0,Int.add_zero] at bad
    exact noLt bad (h y hy).2

private theorem upper {P Q : Family} {p : Value} (s : Supply P) (h : Below Q P) (a : Upper P p) :
    Upper Q p := by
  obtain ⟨k,t,n,f⟩ := a
  obtain ⟨m,g⟩ := h (2*k) (mulPos (positive 1) t)
  obtain ⟨x,w⟩ := s (n+m)
  exact ⟨2*k,mulPos (positive 1) t,m,fun y z =>
    (RelationalTail.split (f x (lower_cutoff (Nat.le_add_right _ _) w)) y).resolve_left
      (g y x z (lower_cutoff (Nat.le_add_left _ _) w))⟩

private theorem zeroSupply : Supply (constant (atom 0)) :=
  fun n => ⟨_,n,Nat.le_refl _,rfl⟩

theorem exact_zero (s : Supply U) (h : Agree U (constant (atom 0))) :
    RationalAnchor.At U (atom 0) := by
  have e : RationalAnchor.ExactOften (constant (atom 0)) (atom 0) :=
    fun n => ⟨_,⟨n,Nat.le_refl _,rfl⟩,rfl⟩
  have c := (NamedGraph.trans s (opposite h) h).1
  intro p
  have z := RationalAnchor.strict e c p
  exact ⟨Iff.trans ⟨lower_transfer s h.1,lower_transfer zeroSupply h.2⟩ z.1,
    Iff.trans ⟨upper s h.2,upper zeroSupply h.1⟩ z.2⟩

private theorem available (h : Available D A) : Supply A := by
  intro n
  obtain ⟨v,t,_⟩ := h n
  exact ⟨v,t⟩

theorem sorted_zero (r : Regular D G M)
    (a : Available D A) (b : Available D B) (ab : Agree A B) :
    RationalAnchor.At (SortedMovingCut.name D G A B) (atom 0) := by
  have d : Bounded D G M := fun x y p q t => (r x y p q t).2.2
  exact exact_zero (SortedMovingCut.supply r a b)
    (agrees_zero d (actual_witness G) (available a) (available b) ab)

-- At a collapsed interval even untreated raw mesh levels work. We need
-- only boundedness and supply, not Cauchy convergence on each fixed row.
theorem raw_zero (d : Bounded D G M)
    (s : ∀ x y, D x → D y → le x y → Supply (window G x y))
    (a : Available D A) (b : Available D B) (ab : Agree A B) :
    RationalAnchor.At (readout D (window G) A B) (atom 0) :=
  exact_zero (OrderedNames.supply a b s)
    (agrees_zero d (actual_raw G) (available a) (available b) ab)

#print axioms actual_witness
#print axioms actual_raw
#print axioms vanishes
#print axioms agrees_zero
#print axioms exact_zero
#print axioms sorted_zero
#print axioms raw_zero
end ZeroCollapse
