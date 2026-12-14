import TurnClassify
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

theorem diagonal (s : Circle S) (t : Circle T) (r : Circle R) (st : Positive S T) :
    (Positive S R ∨ Positive R S) ∨ (Positive T R ∨ Positive R T) := by
  obtain ⟨k,hk,v⟩ := eventually_hit st
  have z : 0<stock k := orderJoin (weak (mulPos (positive 1) hk)) (refl _)
  have w := orderJoin (enough hk (positive 1)) (weak (positive 0))
  rw [Int.add_zero] at w
  obtain ⟨P,p⟩ := RealTurn.dense s _ (ChartOrder.prec z)
  obtain ⟨Q,q⟩ := RealTurn.dense t _ (ChartOrder.prec z)
  obtain ⟨U,u⟩ := RealTurn.dense r _ (ChartOrder.prec z)
  have g := v k (refl _) P Q (trimSample hk w p) (trimSample hk w q)
  have y : apart (stock k) P Q := by
    have e := orderJoin (orderJoin g g) (hit_strict hk g)
    unfold apart stock
    change P.den*Q.den+P.den*Q.den+1 ≤ _
    rw [distributeLeft,Int.one_mul,slide,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
    exact e
  rcases separated p.1 q.1 u.1 y with (a|a)|(a|a)
  · exact .inl (.inl (realize z p u a))
  · exact .inl (.inr (realize z u p a))
  · exact .inr (.inl (realize z q u a))
  exact .inr (.inr (realize z u q a))

-- An edge-counted path from one index to another. The ambient bound n is inclusive.
inductive Chain (n : Nat) (X : Vertices) : Nat → Nat → Nat → Prop where
  | nil {i} : i≤n → Chain n X 0 i i
  | cons {i j l d} : i≤n → Positive (X i) (X j) → Chain n X d j l → Chain n X (Nat.succ d) i l

private theorem hops (h : Incoming n X) (m : Nat) :
    ∃ f : Nat → Nat, (∀ i, i≤m → f i≤n) ∧
      ∀ i, i<m → Positive (X (f (i+1))) (X (f i)) := by
  induction m with
  | zero => exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,fun i e => False.elim (Nat.not_lt_zero i e)⟩
  | succ m ih =>
    obtain ⟨f,p,q⟩ := ih
    obtain ⟨j,l,t⟩ := h (f m) (p _ (Nat.le_refl _))
    refine ⟨fun i => if i=m+1 then j else f i,?_,?_⟩
    · intro i u
      dsimp only
      rcases Nat.eq_or_lt_of_le u with a|a
      · rw [if_pos a];exact l
      rw [if_neg (Nat.ne_of_lt a)];exact p i (Nat.le_of_lt_succ a)
    intro i u
    dsimp only
    rw [if_neg (Nat.ne_of_lt u)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|a
    · rw [if_pos rfl];exact t
    rw [if_neg (Nat.ne_of_lt (Nat.succ_lt_succ a))]
    exact q i a

theorem loop_found (h : Incoming n X) : ∃ d i, Chain n X (Nat.succ d) i i := by
  obtain ⟨f,p,q⟩ := hops h (n+1)
  obtain ⟨i,j,e,l,r⟩ := FreeProofAction.PrimeOrbit.pigeon (n+1) f
    (fun x v => Nat.succ_le_succ (p x v))
  have g : ∃ d, Chain n X (Nat.succ d) (f j) (f i) := by
    clear r
    induction e with
    | refl =>
      exact ⟨0,.cons (p _ l) (q _ l) (.nil (p _ (Nat.le_of_succ_le l)))⟩
    | @step m _ ih =>
      obtain ⟨d,w⟩ := ih (Nat.le_of_succ_le l)
      exact ⟨d+1,.cons (p _ l) (q _ l) w⟩
  obtain ⟨d,w⟩ := g
  rw [r] at w
  exact ⟨d,_,w⟩

#print axioms diagonal
#print axioms loop_found

def FourCycle (n : Nat) (X : Vertices) (i j l d : Nat) :=
  i≤n ∧ j≤n ∧ l≤n ∧ d≤n ∧ Positive (X i) (X j) ∧ Positive (X j) (X l) ∧
  Positive (X l) (X d) ∧ Positive (X d) (X i)

def SmallCycle (n : Nat) (X : Vertices) :=
  (∃ w, Obstruction n X w) ∨ ∃ i j l d, FourCycle n X i j l d

private theorem take_step {r : Nat} (f : Chain n X r i j) (w : r=Nat.succ d) :
    ∃ l, i≤n ∧ Positive (X i) (X l) ∧ Chain n X d l j := by
  cases f with
  | nil _ => contradiction
  | cons u a g =>
    cases Nat.succ.inj w
    exact ⟨_,u,a,g⟩

theorem compress_loop (c : ∀ i, i≤n → Circle (X i)) (m : Nat)
    (b : d≤m) (e : Chain n X (Nat.succ d) i i) : SmallCycle n X := by
  induction m generalizing d with
  | zero =>
    have t := Nat.eq_zero_of_le_zero b
    subst d
    obtain ⟨_,u,a,f⟩ := take_step e rfl
    ·
      cases f
      exact False.elim (Bool.noConfusion (exclusive (c _ u) (c _ u) (i:=false) (j:=true) a a))
  | succ m ih =>
    cases d with
    | zero => exact ih (Nat.zero_le _) e
    | succ d =>
      have g := Nat.le_of_succ_le_succ b
      obtain ⟨j,u,a,f⟩ := take_step e rfl
      obtain ⟨l,v,edge,f⟩ := take_step f rfl
      ·
          cases d with
          | zero =>
            cases f
            exact False.elim (Bool.noConfusion (exclusive (c _ u) (c _ v) (i:=true) (j:=false) a edge))
          | succ d =>
            obtain ⟨t,w,r,f⟩ := take_step f rfl
            ·
              have y : t≤n := by cases f <;> assumption
              rcases diagonal (c _ w) (c _ y) (c _ u) r with (s|s)|(s|s)
              · exact .inl ⟨(i,j,l),⟨u,v,w⟩,a,edge,s⟩
              · exact ih g (.cons u s (.cons w r f))
              · exact .inr ⟨i,j,l,t,u,v,w,y,a,edge,r,s⟩
              exact ih (Nat.le_of_succ_le g) (.cons u s f)

theorem shorten (c : ∀ i, i≤n → Circle (X i)) (h : EveryMiss n X) : SmallCycle n X := by
  obtain ⟨d,i,e⟩ := loop_found ((miss_iff c).mpr h)
  exact compress_loop c d (Nat.le_refl d) e

#print axioms compress_loop
#print axioms shorten
end TurnFlux
