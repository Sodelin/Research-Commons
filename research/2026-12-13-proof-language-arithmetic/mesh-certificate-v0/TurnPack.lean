import TurnAngularPrune
set_option autoImplicit false
namespace TurnFlux.Pivot
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex)
open TurnPair (det)
variable {n i j a b h d : Nat} {F : Nat → Vertex} {k : Int} {r : Nat → Nat}

-- Half-open interval [a,b).  Pivots use ordinary rational orientation
-- comparisons; a sorted quadrant needs no angle measurements.
def Sorted (n : Nat) (F : Nat → Vertex) (r : Nat → Nat) (a b : Nat) :=
  (∀ i, a≤i → i<b → r i≤n) ∧
  (∀ i j, a≤i → i<j → j<b →
    0≤dot (F (r i)) (F (r j)) ∧ 0≤det (F (r i)).num (F (r j)).num)

def width : Nat → Nat
  | 0 => 0
  | h+1 => width h + 1 + width h

theorem size (h : Nat) : width h + 1=2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [width,Nat.add_assoc (width h+1),ih,Nat.pow_succ,Nat.mul_two]

def pack (r : Nat → Nat) : (h : Nat) → Nat → Tree h
  | 0,_ => .leaf
  | h+1,a => .node (pack r h a) (r (a+width h)) (pack r h (a+width h+1))

private theorem end_at (a h : Nat) : a+width (h+1)=a+width h+1+width h := by
  rw [width,←Nat.add_assoc,←Nat.add_assoc]

theorem position {u : Nat} (q : Here u (pack r h a)) :
    ∃ i, a≤i ∧ i<a+width h ∧ u=r i := by
  induction h generalizing a with
  | zero => exact False.elim q
  | succ h ih =>
    rw [pack] at q
    rw [end_at]
    rcases q with z|z|z
    · obtain ⟨i,v,w,t⟩ := ih z
      exact ⟨i,v,Nat.lt_of_lt_of_le w
        (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),t⟩
    · exact ⟨a+width h,Nat.le_add_right _ _,Nat.le_add_right _ _,z⟩
    obtain ⟨i,v,w,t⟩ := ih z
    exact ⟨i,Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_right _ _)) v,w,t⟩

theorem place (u : a≤i) (v : i<a+width h) : Here (r i) (pack r h a) := by
  induction h generalizing a with
  | zero => exact False.elim (Nat.not_lt_of_ge u v)
  | succ h ih =>
    rw [end_at] at v
    rw [pack]
    rcases Nat.lt_trichotomy i (a+width h) with e|e|e
    · exact .inl (ih u e)
    · exact .inr (.inl (congrArg r e))
    exact .inr (.inr (ih e v))

theorem order_pack (s : Sorted n F r a (a+width h)) : Ordered n F (pack r h a) := by
  induction h generalizing a with
  | zero => exact True.intro
  | succ h ih =>
    rw [end_at] at s
    rw [pack]
    have l := Nat.le_add_right a (width h)
    have v := Nat.le_add_right (a+width h+1) (width h)
    have w := Nat.le_trans (Nat.le_succ _) v
    refine ⟨s.1 _ l v,ih ⟨fun i p q => s.1 i p (Nat.lt_of_lt_of_le q w),
         fun i j p q t => s.2 i j p q (Nat.lt_of_lt_of_le t w)⟩,
      ih ⟨fun i p q => s.1 i (Nat.le_trans (Nat.le_succ_of_le l) p) q,
         fun i j p q t => s.2 i j (Nat.le_trans (Nat.le_succ_of_le l) p) q t⟩,?_,?_⟩
    · intro u t
      obtain ⟨i,p,q,e⟩ := position t
      subst u
      obtain ⟨g,r'⟩ := s.2 i _ p q v
      refine ⟨?_,r'⟩
      rw [dot,timesComm,timesComm (F (r (a+width h))).num.2]
      exact g
    intro u t
    obtain ⟨i,p,q,e⟩ := position t
    subst u
    obtain ⟨g,r'⟩ := s.2 _ i l p q
    refine ⟨g,?_⟩
    rw [reverse]
    have z := negOrder r'
    rw [Int.neg_zero] at z
    exact z
#print axioms size
#print axioms position
#print axioms place
#print axioms order_pack

abbrev Blocks := Nat → Nat → Nat
variable {R : Blocks}

def forest (h : Nat) (R : Blocks) : (d : Nat) → Forest h d
  | 0 => .nil
  | d+1 => .cons (pack (R d) h 0) (forest h R d)

def Index (n : Nat) (F : Nat → Vertex) (h d : Nat) (R : Blocks) :=
  (∀ j, j<d → Sorted n F (R j) 0 (width h)) ∧
  (∀ i, i≤n → ∃ j t, j<d ∧ t<width h ∧ R j t=i)

theorem prepare (v : ∀ j, j<d → Sorted n F (R j) 0 (width h)) :
    Ready n F (forest h R d) := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [forest]
    refine ⟨order_pack ?_,ih (fun j e => v j (Nat.lt_succ_of_lt e))⟩
    rw [Nat.zero_add]
    exact v d (Nat.lt_succ_self _)

theorem present {t : Nat} (v : j<d) (w : t<width h) : Has (R j t) (forest h R d) := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero _ v)
  | succ d ih =>
    rw [forest]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with e|e
    · subst j
      exact .inl (place (Nat.zero_le _) (by rw [Nat.zero_add];exact w))
    exact .inr (ih e)

theorem certify (z : Index n F h d R) :
    Ready n F (forest h R d) ∧ ∀ i, i≤n → Has i (forest h R d) := by
  refine ⟨prepare z.1,?_⟩
  intro i u
  obtain ⟨j,t,v,w,e⟩ := z.2 i u
  subst i
  exact present v w

/-- Four ordered blocks of 2^h−1 slots, with repetitions allowed.
   A shorter block can repeat its final entry; empty ones can be filled
   by an arbitrary single repeated valid label. No cross-block order.
   Totals below are for table construction, excluding preparing the index. -/
theorem four_blocks (c : ∀ i, i≤n → UnitVertex (F i)) (p : 0<k) (z : Index n F h 4 R) :
    (tab k F (forest h R 4) (n+1)).hits ≤ h*4*(n+1) ∧
    (tab k F (forest h R 4) (n+1)).signs ≤ h*4*(n+1) ∧
    ((tab k F (forest h R 4) (n+1)).ok=true ↔ covers n k F=true) ∧
    (covers n k F=true → ∃ w, scan n k F (forest h R 4)=some w ∧ Stream.Receipt n k F w) := by
  obtain ⟨r,l⟩ := certify z
  have t := totals (F:=F) (k:=k) (forest h R 4) (n+1)
  exact ⟨t.1,Nat.le_trans t.2 t.1,exact_cover c p r l,success c p r l⟩

#print axioms prepare
#print axioms present
#print axioms certify
#print axioms four_blocks
end TurnFlux.Pivot

