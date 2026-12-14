import TurnInspect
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

variable {w : Indices} {v : Verdict}

def SeparatedPairs (n : Nat) (X : Vertices) :=
  ∀ i, i≤n → ∀ j, j≤n → Short (X i) (X j)

def Obstruction (n : Nat) (X : Vertices) (w : Indices) :=
  InRange n w ∧ Positive (X w.1) (X w.2.1) ∧
    Positive (X w.2.1) (X w.2.2) ∧ Positive (X w.2.2) (X w.1)

def Correct (n : Nat) (X : Vertices) : Verdict → Prop
  | .inl U => UnitVertex U ∧ ∀ i, i≤n → Positive (embed U) (X i)
  | .inr w => Obstruction n X w

theorem obstructs (c : ∀ i, i≤n → Circle (X i)) (p : Obstruction n X w) : ¬Joint n X := by
  obtain ⟨⟨i,j,l⟩,x,y,z⟩ := p
  rintro ⟨S,s,h⟩
  exact three (c _ i) (c _ j) (c _ l) x y z s (h _ i) (h _ j) (h _ l)

theorem inspection (p : Frame n X (effort k) F) (e : inspect n k F=some v) : Correct n X v := by
  unfold inspect at e
  cases h : encloseAll n k F with
  | some U =>
    rw [h] at e
    cases e
    exact encloseAll_ok p h
  | none =>
    rw [h] at e
    dsimp only at e
    split at e
    next t =>
      cases e
      obtain ⟨⟨i,j,l⟩,x,y,z⟩ := checked_cycle.mp t
      have u := effort_pos k
      exact ⟨⟨i,j,l⟩,realize u (p _ i) (p _ j) x,realize u (p _ j) (p _ l) y,
        realize u (p _ l) (p _ i) z⟩
    contradiction

theorem pair_tail (s : Circle S) (t : Circle T) (e : Short S T) :
    Eventually (fun k => ∀ A B, Sample (precision k) S A →
      Sample (precision k) T B → SpanHit k A B) := by
  obtain ⟨U,u,x,y⟩ := (open_half s t).mp e
  obtain ⟨a,p,f⟩ := eventually_hit x
  obtain ⟨b,_,g⟩ := eventually_hit y
  obtain ⟨m,l,r⟩ := over a b
  refine ⟨m,tri p l,?_⟩
  intro k q A B i j
  have v := RealTurn.fix u (ChartOrder.prec (k:=k) (tri p (tri l q)))
  exact ⟨U,u,f k (tri l q) _ _ v i,g k (tri r q) _ _ v j⟩

theorem all_pairs_tail (c : ∀ i, i≤n → Circle (X i)) (h : SeparatedPairs n X) :
    Eventually (fun k => ∀ F, Frame n X k F → AllPairs n k F) := by
  let p (i j : Nat) (k : Int) := ∀ A B, Sample (precision k) (X i) A →
    Sample (precision k) (X j) B → SpanHit k A B
  have t (i : Nat) (a : i≤n) : Eventually (fun k => ∀ j, j≤n → p i j k) :=
    finite_tail (p:=p i) (fun j b => pair_tail (c i a) (c j b) (h i a j b))
  obtain ⟨m,l,w⟩ := finite_tail (p:=fun i k => ∀ j, j≤n → p i j k) t
  exact ⟨m,l,fun k e _ f i a j b => w k e i a j b _ _ (f i a) (f j b)⟩

theorem inspect_tail (c : ∀ i, i≤n → Circle (X i)) (h : SeparatedPairs n X) :
    Eventually (fun k => ∀ F, Frame n X (effort k) F → ∃ v, inspect n k F=some v ∧ Correct n X v) := by
  obtain ⟨m,l,t⟩ := all_pairs_tail c h
  refine ⟨m,l,?_⟩
  intro k e F f
  have hk : 0<k := tri l e
  obtain ⟨v,g⟩ := returns hk (t k e F (fun i a => trimSample hk (leverage hk) (f i a)))
    (fun i a => (f i a).1)
  exact ⟨v,g,inspection f g⟩

/-- The two alternatives are positive and mutually exclusive. The
hypothesis concerns *all* pairs, not only consecutive vertices. -/
theorem alternative (c : ∀ i, i≤n → Circle (X i)) (h : SeparatedPairs n X) :
    RationalJoint n X ∨ ∃ w, Obstruction n X w := by
  obtain ⟨m,_,r⟩ := inspect_tail c h
  obtain ⟨F,l⟩ := sample_all (n+1) X (fun j q => c j (Nat.le_of_lt_succ q)) _
    (ChartOrder.prec (effort_pos m))
  obtain ⟨v,_,a⟩ := r m (refl _) F (fun j q => l j (Nat.succ_le_succ q))
  cases v with
  | inl U => exact .inl ⟨U,a⟩
  | inr w => exact .inr ⟨w,a⟩

theorem failure_iff (c : ∀ i, i≤n → Circle (X i)) (h : SeparatedPairs n X) :
    ¬Joint n X ↔ ∃ w, Obstruction n X w := by
  constructor
  · intro e
    exact (alternative c h).resolve_left (fun r => e ((rational_iff c).mpr r))
  rintro ⟨_,w⟩
  exact obstructs c w

private def demo (n k : Nat) (f : Nat → Vertex) : Option (Sum Raw Indices) :=
  (inspect n (Int.ofNat k) f).map (fun v => match v with
    | .inl U => .inl U.num
    | .inr w => .inr w)

#eval (demo 1 2 walk,demo 4 25 walk,demo 1 25
  (fun i => if i=0 then RealTurn.one else antipode RealTurn.one))

#print axioms obstructs
#print axioms inspection
#print axioms pair_tail
#print axioms all_pairs_tail
#print axioms inspect_tail
#print axioms alternative
#print axioms failure_iff
end TurnFlux
