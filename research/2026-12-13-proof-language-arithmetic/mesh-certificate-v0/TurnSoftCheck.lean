import TurnSoft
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


def testRow (k : Int) (F : Nat → Vertex) (f : SignRow) : Nat → Bool
  | 0 => true
  | j+1 =>
      if f j=f (j+1) then testRow k F f j
      else if miss k (F j) (F (j+1)) then false else testRow k F f j

def labels (n : Nat) (F : Nat → Vertex) := fun i => mark (axis n F) (F i)
def softEmit (n : Nat) (k : Int) (F : Nat → Vertex) : Option Int :=
  if threshold (n+1)≤k then
    if testRow k F (labels n F) n then some (score n (signs F) F) else none
  else none

variable {f : SignRow}
private theorem test_edge : miss k A B=false ↔ good k A B := by
  unfold miss
  split
  next h => exact ⟨fun _ => .inl h,fun _ => rfl⟩
  next h =>
    split
    next g => exact ⟨fun _ => .inr g,fun _ => rfl⟩
    next g => exact ⟨fun t => Bool.noConfusion t,fun e => False.elim (e.elim h g)⟩


theorem test_row : testRow k F f n=true ↔
    ∀ j, j<n → f j≠f (j+1) → good k (F j) (F (j+1)) := by
  induction n with
  | zero => exact ⟨fun _ _ l => False.elim (Nat.not_lt_zero _ l),fun _ => rfl⟩
  | succ n ih =>
    rw [testRow]
    constructor
    · intro h j u w
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with r|r
      · cases r
        rw [if_neg w] at h
        cases e : miss k (F n) (F (n+1))
        · exact test_edge.mp e
        rw [if_pos e] at h
        contradiction
      apply ih.mp _ j r w
      split at h
      · exact h
      split at h
      · contradiction
      exact h
    intro w
    have q := ih.mpr (fun j e => w j (Nat.lt_succ_of_lt e))
    split
    · exact q
    next h =>
      rw [test_edge.mpr (w n (Nat.lt_succ_self _) h)]
      exact q

theorem soft_accept (c : ∀ i, i≤n → Circle (X i)) (p : Frame n X k F) (e : softEmit n k F=some z) :
    SoftCount n X z := by
  unfold softEmit at e
  split at e
  next h =>
    split at e
    next g =>
      cases e
      have o := threshold_pos (n+1)
      have t : Transverse n X (embed (axis n F)) (labels n F) :=
        ⟨RealTurn.embedded (certified _ _), fun i l => sound (n:=n+1) (X:=X)
          (fun j u => trimSample o h (p j (Nat.le_of_lt_succ u))) (Nat.succ_le_succ l)⟩
      have w : Valid n X (labels n F) (signs F) :=
        fun i j q => validated (tri o h) (p _ (Nat.le_of_lt j)) (p _ j) (test_row.mp g _ j q)
      refine ⟨⟨c,?_⟩,_,_,_,t,w,rfl⟩
      intro i l
      by_cases a : labels n F i=labels n F (i+1)
      · have u := t.2 i (Nat.le_of_lt l)
        rw [a] at u
        exact .inr ⟨_,_,t.1,u,t.2 _ l⟩
      have r := w i l a
      cases b : signs F i
      · rw [b] at r;exact .inl (.inr r)
      rw [b] at r;exact .inl (.inl r)
    contradiction
  contradiction

theorem all_stops (a : Loose n X) (h : 0<t) :
    ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ F, Frame n X k F → ∀ U, UnitVertex U →
      ∀ j, j<n → good t U (F j) → good t U (F (j+1)) →
      mark U (F j)=mark U (F (j+1)) ∨ good k (F j) (F (j+1)) := by
  induction n with
  | zero => exact ⟨1,positive 0,fun _ _ _ _ _ _ i e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    obtain ⟨m,w,p⟩ := ih ⟨fun i l => a.1 i (Nat.le_succ_of_le l),fun i l => a.2 i (Nat.lt_succ_of_lt l)⟩
    obtain ⟨l,_,r⟩ := regular h (a.2 n (Nat.lt_succ_self _))
    obtain ⟨b,s,q⟩ := over m l
    refine ⟨b,tri w s,?_⟩
    intro k u F y U v j e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with i|i
    · rw [i]
      exact r k (tri q u) U _ _ v (y _ (Nat.le_succ _)) (y _ (Nat.le_refl _))
    exact p k (tri s u) F (fun z g => y z (Nat.le_succ_of_le g)) U v j i

theorem soft_eventual (a : Loose n X) :
    ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ F, Frame n X k F →
      softEmit n k F=some (score n (signs F) F) := by
  obtain ⟨m,w,p⟩ := all_stops a (threshold_pos (n+1))
  obtain ⟨b,s,t⟩ := over m (threshold (n+1))
  refine ⟨b,tri w s,?_⟩
  intro k u F y
  have l (i : Nat) (e : i≤n) : good (threshold (n+1)) (axis n F) (F i) :=
    margin (fun j f => (y j (Nat.le_of_lt_succ f)).1) (Nat.succ_le_succ e)
  have q := p k (tri s u) F y (axis n F) (certified _ _)
  have g : testRow k F (labels n F) n=true :=
    test_row.mpr fun i j r => (q i j (l i (Nat.le_of_lt j)) (l _ j)).resolve_left r
  rw [softEmit,if_pos (tri t u),if_pos g]

theorem loose_iff (c : ∀ i, i≤n → Circle (X i)) :
    Loose n X ↔ ∃ k F z, Frame n X k F ∧ softEmit n k F=some z := by
  constructor
  · intro h
    obtain ⟨m,w,r⟩ := soft_eventual h
    obtain ⟨F,l⟩ := sample_all (n+1) X (fun j q => c j (Nat.le_of_lt_succ q)) _ (ChartOrder.prec w)
    have f : Frame n X m F := fun j q => l j (Nat.succ_le_succ q)
    exact ⟨m,F,_,f,r m (refl _) F f⟩
  rintro ⟨_,_,_,f,e⟩
  exact (soft_accept c f e).1

theorem soft_stable (h : Loose n X) (l : ChartChord.SameSite (X 0) (X n)) :
    ∃ z : Int, SoftCount n X z ∧ ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ F,
      Frame n X k F → softEmit n k F=some z := by
  obtain ⟨_,_,z,f,e⟩ := (loose_iff h.1).mp h
  have g := soft_accept h.1 f e
  obtain ⟨m,w,r⟩ := soft_eventual h
  refine ⟨z,g,m,w,?_⟩
  intro k u A a
  have v := r k u A a
  rw [v,soft_unique (soft_accept h.1 a v) g l
    (fun _ _ => ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩)]

private def paused (b : Bool) : Nat → Vertex
  | 2 => ⟨(0,if b then 1 else -1),1,positive 0⟩
  | 3 => ⟨(-1,0),1,positive 0⟩
  | 4 => ⟨(0,if b then -1 else 1),1,positive 0⟩
  | _ => RealTurn.one

#eval (emit 5 50 (paused true),softEmit 5 50 (paused true),softEmit 5 50 (paused false),
  softEmit 1 100 (fun _ => RealTurn.one),
  softEmit 1 100 (fun i => if i=0 then RealTurn.one else antipode RealTurn.one))

#print axioms test_row
#print axioms soft_accept
#print axioms all_stops
#print axioms soft_eventual
#print axioms loose_iff
#print axioms soft_stable
end TurnFlux
