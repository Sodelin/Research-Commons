import TurnAnchor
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

def Triple (D S T : Site) :=
  ∃ C, Circle C ∧ Positive C D ∧ Positive C S ∧ Positive C T

-- Repeats are allowed, so the same statement covers one or two vertices.
def Star (n : Nat) (D : Site) (X : Vertices) :=
  ∀ i, i≤n → ∀ j, j≤n → Triple D (X i) (X j)

def Triples (n : Nat) (X : Vertices) :=
  ∀ i, i≤n → Star n (X i) X

def Eventually (p : Int → Prop) :=
  ∃ m : Int, 0<m ∧ ∀ k, m≤k → p k

/-- No choice function over names: combine finitely many tail bounds by induction. -/
theorem finite_tail {p : Nat → Int → Prop} (h : ∀ i, i≤n → Eventually (p i)) :
    Eventually (fun k => ∀ i, i≤n → p i k) := by
  induction n with
  | zero =>
    obtain ⟨m,l,r⟩ := h 0 (Nat.le_refl _)
    refine ⟨m,l,?_⟩
    intro k u i e
    rw [Nat.eq_zero_of_le_zero e]
    exact r k u
  | succ n ih =>
    obtain ⟨m,l,r⟩ := ih (fun i j => h i (Nat.le_succ_of_le j))
    obtain ⟨t,_,q⟩ := h _ (Nat.le_refl _)
    obtain ⟨b,s,v⟩ := over m t
    refine ⟨b,tri l s,?_⟩
    intro k e i u
    rcases Nat.eq_or_lt_of_le u with w|w
    · rw [w]; exact q _ (tri v e)
    exact r k (tri s e) i (Nat.le_of_lt_succ w)

theorem triple_tail (h : Triple D S T) :
    Eventually (fun k => ∀ O A B, Sample (precision k) D O →
      Sample (precision k) S A → Sample (precision k) T B → TripleHit k O A B) := by
  obtain ⟨C,c,d,a,b⟩ := h
  obtain ⟨m,p,r⟩ := eventually_hit d
  obtain ⟨l,_,f⟩ := eventually_hit a
  obtain ⟨s,_,g⟩ := eventually_hit b
  obtain ⟨t,y,z⟩ := over l s
  obtain ⟨w,u,v⟩ := over m t
  refine ⟨w,tri p u,?_⟩
  intro k e O A B o h q
  have x := tri v e
  obtain ⟨U,a⟩ := RealTurn.dense c _ (ChartOrder.prec (k:=k) (tri p (tri u e)))
  exact ⟨U,a.1,r k (tri u e) _ _ a o,f k (tri y x) _ _ a h,g k (tri z x) _ _ a q⟩

theorem star_tail (h : Star n D X) :
    Eventually (fun k => ∀ O F, Sample (precision k) D O → Frame n X k F → FanHit n k O F) := by
  let p (i j : Nat) (k : Int) := ∀ O A B, Sample (precision k) D O →
    Sample (precision k) (X i) A → Sample (precision k) (X j) B → TripleHit k O A B
  have t (i : Nat) (a : i≤n) : Eventually (fun k => ∀ j, j≤n → p i j k) :=
    finite_tail (p:=p i) (fun j b => triple_tail (h i a j b))
  obtain ⟨m,l,w⟩ := finite_tail (p:=fun i k => ∀ j, j≤n → p i j k) t
  exact ⟨m,l,fun k e _ _ o f i a j b => w k e i a j b _ _ _ o (f i a) (f j b)⟩

/-- The scan uses no patch witnesses as input. All sufficiently fine
genuine frames succeed; the returned rational references may vary. -/
theorem star_success (d : Circle D) (h : Star n D X) :
    Eventually (fun k => ∀ F, Frame n X (effort k) F → encloseAll n k F=some (pivot n k F)) := by
  obtain ⟨m,l,r⟩ := star_tail h
  refine ⟨m,l,?_⟩
  intro k e F f
  have u : 0<k := tri l e
  obtain ⟨O,o⟩ := RealTurn.dense d _ (ChartOrder.prec u)
  exact fan_success (fun i a => (f i a).1) u (r k e O F o
    (fun j b => trimSample u (leverage u) (f j b)))

theorem star_joint (c : ∀ j, j≤n → Circle (X j)) (d : Circle D) (h : Star n D X) : Joint n X := by
  obtain ⟨m,_,r⟩ := star_success d h
  obtain ⟨F,l⟩ := sample_all (n+1) X (fun j q => c j (Nat.le_of_lt_succ q)) _
    (ChartOrder.prec (effort_pos m))
  have f : Frame n X (effort m) F := fun j q => l j (Nat.succ_le_succ q)
  exact (joint_iff c).mpr ⟨m,F,_,f,r m (refl _) F f⟩

theorem anchored (c : ∀ j, j≤n → Circle (X j)) (a : i≤n) :
    Joint n X ↔ Star n (X i) X := by
  constructor
  · rintro ⟨S,s,h⟩
    exact fun j b l e => ⟨S,s,h i a,h j b,h l e⟩
  exact star_joint c (c i a)

theorem helly (c : ∀ j, j≤n → Circle (X j)) : Joint n X ↔ Triples n X :=
  ⟨fun h _ e => (anchored c e).mp h,fun h => (anchored c (Nat.zero_le _)).mpr (h _ (Nat.zero_le _))⟩

theorem sharp : (∀ i j, Hemisphere (retrace i) (retrace j)) ∧
    SoftCount 4 retrace 0 ∧ ¬Triples 4 retrace ∧ ∀ i, i≤4 → ¬Star 4 (retrace i) retrace := by
  have c (j : Nat) (_ : j≤4) : Circle (retrace j) := RealTurn.embedded (walk_unit j)
  exact ⟨pairwise_patch,retrace_accept.2.1,fun h => retrace_reject ((helly c).mpr h),
    fun i e h => retrace_reject ((anchored c e).mpr h)⟩

#print axioms finite_tail
#print axioms triple_tail
#print axioms star_tail
#print axioms star_success
#print axioms star_joint
#print axioms anchored
#print axioms helly
#print axioms sharp
end TurnFlux
