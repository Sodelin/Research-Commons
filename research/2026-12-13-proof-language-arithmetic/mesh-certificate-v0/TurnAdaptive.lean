import TurnClosed
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}

private theorem shrink (hm : 0<m) (e : m≤k) (f : Sample (precision k) S A) :
    Sample (precision m) S A := by
  have t := positive 1
  have q : precision m ≤ precision k := scale t (scale t (scale t (scale t e)))
  exact ⟨f.1,CircleSigned.trim (ChartOrder.prec hm) q f.2.1,
    CircleSigned.trim (ChartOrder.prec hm) q f.2.2⟩

theorem validated (hk : 0<k) (a : Sample (precision k) S A)
    (b : Sample (precision k) T B) (e : good k A B) : Side S T (mark A B) := by
  rcases e with h|h
  · have z := reflectPos hk (tri (mulPos A.pos B.pos) h)
    rw [mark,decide_eq_true z]
    exact realize hk a b h
  have z := reflectPos hk (tri (mulPos B.pos A.pos) h)
  rw [reverse] at z
  have q := negOrder (weak z)
  rw [Int.neg_zero,Int.neg_neg] at q
  rw [mark,decide_eq_false (noLt q)]
  exact realize hk b a h

theorem eventually_hit (p : Positive S T) :
    ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ A B, Sample (precision k) S A →
      Sample (precision k) T B → hit k A B := by
  obtain ⟨m,h,t⟩ := ChartOrder.replay p
  have u : m≤2*m := by
    have r := scale h (show (1:Int)≤2 by decide)
    rw [timesComm _ 1,Int.one_mul,timesComm _ 2] at r
    exact r
  have l := mulPos (positive 1) (mulPos (positive 1) h)
  refine ⟨_,l,?_⟩
  intro k e A B a b
  have v := tri (tri u (scale (positive 1) u)) e
  have r := shrink h v a
  have s := shrink h v b
  have f := t _ _ _ _ r.2.1 r.2.2 s.2.1 s.2.2
  change A.den*B.den*(A.den*B.den)≤2*(2*m)*(_*(A.den*B.den)-_*(A.den*B.den)) at f
  rw [←subTimes,←slide (2*(2*m)),timesComm (2*(2*m)*_) (A.den*B.den)] at f
  have o := unscale (mulPos A.pos B.pos) f
  exact tri o (rightScale (reflectPos l (tri (mulPos A.pos B.pos) o)) e)

def Strict (n : Nat) (X : Vertices) := ∀ j, j<n →
  Positive (X j) (X (j+1)) ∨ Positive (X (j+1)) (X j)

def Frame (n : Nat) (X : Vertices) (k : Int) (F : Nat → Vertex) :=
  ∀ j, j≤n → Sample (precision k) (X j) (F j)

private theorem merge (_u : 0<m) (_v : 0<k) : ∃ l : Int, m≤l ∧ k≤l := by
  by_cases e : m<k
  · exact ⟨k,weak e,refl _⟩
  exact ⟨m,refl _,order e⟩

theorem eventually_good (h : Strict n X) :
    ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ F, Frame n X k F →
      ∀ j, j<n → good k (F j) (F (j+1)) := by
  induction n with
  | zero => exact ⟨1,positive 0,fun _ _ _ _ i l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ n ih =>
    obtain ⟨m,p,r⟩ := ih (fun i l => h i (Nat.lt_succ_of_lt l))
    have w : ∃ b : Int, 0<b ∧ ∀ k, b≤k → ∀ F, Frame (n+1) X k F → good k (F n) (F (n+1)) := by
      rcases h _ (Nat.lt_succ_self _) with u|u
      · obtain ⟨b,q,f⟩ := eventually_hit u
        exact ⟨b,q,fun k t F g => .inl (f k t _ _ (g n (Nat.le_succ _)) (g _ (Nat.le_refl _)))⟩
      obtain ⟨b,q,f⟩ := eventually_hit u
      exact ⟨b,q,fun k t F g => .inr (f k t _ _ (g _ (Nat.le_refl _)) (g n (Nat.le_succ _)))⟩
    obtain ⟨b,g,w⟩ := w
    obtain ⟨l,s,t⟩ := merge p g
    refine ⟨l,tri p s,?_⟩
    intro k z F f i e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with v|v
    · rw [v]
      exact w k (tri t z) F f
    exact r k (tri s z) F (fun j u => f j (Nat.le_succ_of_le u)) i v

def check (k : Int) (F : Nat → Vertex) : Nat → Bool
  | 0 => true
  | j+1 => if miss k (F j) (F (j+1)) then false else check k F j

private theorem test_edge : miss k A B=false ↔ good k A B := by
  unfold miss
  split
  next h => exact ⟨fun _ => .inl h,fun _ => rfl⟩
  next h =>
    split
    next g => exact ⟨fun _ => .inr g,fun _ => rfl⟩
    next g => exact ⟨fun t => Bool.noConfusion t,fun e => False.elim (e.elim h g)⟩

theorem checked : check k F n=true ↔ ∀ j, j<n → good k (F j) (F (j+1)) := by
  induction n with
  | zero => exact ⟨fun _ _ l => False.elim (Nat.not_lt_zero _ l),fun _ => rfl⟩
  | succ n ih =>
    rw [check]
    cases e : miss k (F n) (F (n+1))
    · constructor
      · intro h j u
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with r|r
        · rw [r];exact test_edge.mp e
        exact ih.mp h j r
      exact fun h => ih.mpr (fun _ r => h _ (Nat.lt_succ_of_lt r))
    exact ⟨fun t => Bool.noConfusion (show false=true from t),
      fun u => False.elim (exact_miss.mp e (u n (Nat.lt_succ_self _)))⟩

def signs (F : Nat → Vertex) (j : Nat) := mark (F j) (F (j+1))

/-- Returns none for an insufficient observation; requires genuine unit snapshots. -/
def emit (n : Nat) (k : Int) (F : Nat → Vertex) : Option Int :=
  if threshold (n+1)≤k then
    if check k F n then some (score n (signs F) F) else none
  else none

theorem accepted (c : ∀ i, i≤n → Circle (X i)) (p : Frame n X k F) (e : emit n k F=some z) : Count n X z ∧ Strict n X := by
  unfold emit at e
  split at e
  next h =>
    split at e
    next g =>
      have o := threshold_pos (n+1)
      have t : Route n X (signs F) := by
        exact ⟨c,fun i j => validated (tri o h) (p _ (Nat.le_of_lt j)) (p _ j) (checked.mp g _ j)⟩
      cases e
      refine ⟨run t F (fun i j => shrink o h (p i j)),?_⟩
      intro i l
      have m := t.2 i l
      cases v : signs F i
      · rw [v] at m;exact .inr m
      rw [v] at m;exact .inl m
    contradiction
  contradiction

theorem eventual (h : Strict n X) :
    ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ F, Frame n X k F →
      emit n k F=some (score n (signs F) F) := by
  obtain ⟨m,w,r⟩ := eventually_good h
  obtain ⟨b,s,t⟩ := merge w (threshold_pos (n+1))
  refine ⟨b,tri w s,?_⟩
  intro k e F f
  rw [emit,if_pos (tri t e),if_pos (checked.mpr (r k (tri s e) F f))]

theorem strict_iff (c : ∀ i, i≤n → Circle (X i)) :
    Strict n X ↔ ∃ k F z, Frame n X k F ∧ emit n k F=some z := by
  constructor
  · intro h
    obtain ⟨m,w,r⟩ := eventual h
    obtain ⟨F,l⟩ := sample_all (n+1) X (fun j q => c j (Nat.le_of_lt_succ q)) _ (ChartOrder.prec w)
    have f : Frame n X m F := fun j q => l j (Nat.succ_le_succ q)
    exact ⟨m,F,_,f,r m (refl _) F f⟩
  rintro ⟨_,_,_,f,e⟩
  exact (accepted c f e).2

theorem stable (c : ∀ i, i≤n → Circle (X i)) (h : Strict n X)
    (l : ChartChord.SameSite (X 0) (X n)) :
    ∃ z : Int, Count n X z ∧ ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ F,
      Frame n X k F → emit n k F=some z := by
  obtain ⟨_,_,z,f,e⟩ := (strict_iff c).mp h
  have g := (accepted c f e).1
  obtain ⟨m,w,r⟩ := eventual h
  refine ⟨z,g,m,w,?_⟩
  intro k u A a
  have v := r k u A a
  rw [v,unique (accepted c a v).1 g l
    (fun _ _ => ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩)]

private def demo (b : Bool) : Nat → Vertex
  | 1 => ⟨(0,if b then 1 else -1),1,positive 0⟩
  | 2 => ⟨(-1,0),1,positive 0⟩
  | 3 => ⟨(0,if b then -1 else 1),1,positive 0⟩
  | _ => RealTurn.one

#eval (emit 4 24 (demo true), emit 4 25 (demo true), emit 4 25 (demo false),
  emit 1 100 (fun _ => RealTurn.one), emit 0 9 (fun _ => RealTurn.one))

#print axioms validated
#print axioms eventually_hit
#print axioms eventually_good
#print axioms checked
#print axioms accepted
#print axioms eventual
#print axioms strict_iff
#print axioms stable
end TurnFlux
