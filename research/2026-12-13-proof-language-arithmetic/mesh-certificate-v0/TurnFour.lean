import TurnShorten
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}
variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}


variable {O : Vertex} {R : Site} {b c : Nat}

variable {j l d : Nat}


def Selection (b n : Nat) (X : Vertices) :=
  ∃ f : Nat → Nat, (∀ i, i≤b → f i≤n) ∧ EveryMiss b (fun i => X (f i))

def four (i j l d : Nat) : Nat → Nat
  | 0 => i
  | 1 => j
  | 2 => l
  | _ => d

theorem up_to_3 (v : i≤3) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  rcases Nat.eq_or_lt_of_le v with p|p
  · exact .inr (.inr (.inr p))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with g|g
  · exact .inr (.inr (.inl g))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with r|r
  · exact .inr (.inl r)
  exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ r))

theorem selected (c : ∀ i, i≤n → Circle (X i)) (g : SmallCycle n X) :
    ∃ i j l d, i≤n ∧ j≤n ∧ l≤n ∧ d≤n ∧ EveryMiss 3 (fun r => X (four i j l d r)) := by
  have t (i j l d : Nat) (u : i≤n) (v : j≤n) (w : l≤n) (r : d≤n)
      (h : Incoming 3 (fun m => X (four i j l d m))) :
      EveryMiss 3 (fun m => X (four i j l d m)) := by
    refine (miss_iff ?_).mp h
    intro m s
    rcases up_to_3 s with rfl|rfl|rfl|rfl
    · exact c _ u
    · exact c _ v
    · exact c _ w
    exact c _ r
  rcases g with ⟨⟨i,j,l⟩,⟨u,v,w⟩,p,q,r⟩|⟨i,j,l,d,u,v,w,z,p,q,r,s⟩
  · refine ⟨i,j,l,i,u,v,w,u,t _ _ _ _ u v w u ?_⟩
    intro m e
    rcases up_to_3 e with rfl|rfl|rfl|rfl
    · exact ⟨2,by decide,r⟩
    · exact ⟨0,by decide,p⟩
    · exact ⟨1,by decide,q⟩
    exact ⟨2,by decide,r⟩
  refine ⟨i,j,l,d,u,v,w,z,t _ _ _ _ u v w z ?_⟩
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact ⟨3,by decide,s⟩
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,q⟩
  exact ⟨2,by decide,r⟩

theorem selected_four (c : ∀ i, i≤n → Circle (X i)) (g : SmallCycle n X) :
    Selection 3 n X := by
  obtain ⟨i,j,l,d,u,v,w,z,r⟩ := selected c g
  refine ⟨four i j l d,?_,r⟩
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact u
  · exact v
  · exact w
  exact z

theorem selection_miss (g : Selection b n X) : EveryMiss n X := by
  obtain ⟨f,p,q⟩ := g
  intro S s
  obtain ⟨i,e,r⟩ := q S s
  exact ⟨f i,p _ e,r⟩

theorem small_iff (c : ∀ i, i≤n → Circle (X i)) :
    EveryMiss n X ↔ SmallCycle n X :=
  ⟨shorten c,fun h => selection_miss (selected_four c h)⟩

theorem four_iff (c : ∀ i, i≤n → Circle (X i)) :
    EveryMiss n X ↔ Selection 3 n X :=
  ⟨fun h => selected_four c (shorten c h),selection_miss⟩

private theorem collide : ∀ i j l d : Fin 3,
    i.val=j.val ∨ i.val=l.val ∨ i.val=d.val ∨ j.val=l.val ∨ j.val=d.val ∨ l.val=d.val := by decide

private theorem not_four (c : ∀ i, i≤2 → Circle (X i)) (g : FourCycle 2 X i j l d) : False := by
  obtain ⟨u,v,w,z,p,q,r,s⟩ := g
  have a {i j : Nat} (b : i≤2) (k : j≤2) (e : Positive (X i) (X j)) (f : Positive (X j) (X i)) :
      False := Bool.noConfusion (exclusive (c i b) (c j k) (i:=true) (j:=false) e f)
  have m : i=j ∨ i=l ∨ i=d ∨ j=l ∨ j=d ∨ l=d :=
    collide ⟨i,Nat.succ_le_succ u⟩ ⟨j,Nat.succ_le_succ v⟩ ⟨l,Nat.succ_le_succ w⟩ ⟨d,Nat.succ_le_succ z⟩
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a u u p p
  · exact a u v p q
  · exact a u u s s
  · exact a v v q q
  · exact a v w q r
  exact a w w r r

theorem three_iff (c : ∀ i, i≤n → Circle (X i)) :
    Selection 2 n X ↔ ∃ w, Obstruction n X w := by
  constructor
  · rintro ⟨f,b,h⟩
    have a (i : Nat) (e : i≤2) : Circle (X (f i)) := c _ (b i e)
    rcases shorten a h with ⟨⟨i,j,l⟩,⟨u,v,w⟩,p,q,r⟩|⟨_,_,_,_,t⟩
    · exact ⟨(f i,f j,f l),⟨b _ u,b _ v,b _ w⟩,p,q,r⟩
    exact False.elim (not_four a t)
  rintro ⟨⟨i,j,l⟩,⟨u,v,w⟩,p,q,r⟩
  have a {m : Nat} (b : m≤2) : m=0 ∨ m=1 ∨ m=2 := by
    rcases Nat.eq_or_lt_of_le b with z|z
    · exact .inr (.inr z)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ z) with z|z
    · exact .inr (.inl z)
    exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z))
  have b (m : Nat) (s : m≤2) : four i j l i m ≤ n := by
    rcases a s with rfl|rfl|rfl
    · exact u
    · exact v
    exact w
  refine ⟨_,b,(miss_iff (fun m s => c _ (b m s))).mp ?_⟩
  intro m e
  rcases a e with rfl|rfl|rfl
  · exact ⟨2,by decide,r⟩
  · exact ⟨0,by decide,p⟩
  exact ⟨1,by decide,q⟩

theorem four_sharp : Selection 3 3 axesSite ∧ ¬Selection 2 3 axesSite := by
  have c (i : Nat) (e : i≤3) : Circle (axesSite i) := by
    rcases up_to_3 e with rfl|rfl|rfl|rfl
    · exact RealTurn.embedded (show UnitVertex (axes 0) by rfl)
    · exact RealTurn.embedded (show UnitVertex (axes 1) by rfl)
    · exact RealTurn.embedded (show UnitVertex (axes 2) by rfl)
    exact RealTurn.embedded (show UnitVertex (axes 3) by rfl)
  exact ⟨(four_iff c).mp four_miss,fun h => no_triangle ((three_iff c).mp h)⟩

#print axioms up_to_3
#print axioms selected
#print axioms selected_four
#print axioms selection_miss
#print axioms small_iff
#print axioms four_iff
#print axioms three_iff
#print axioms four_sharp
end TurnFlux
