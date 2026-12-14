import TurnRetrace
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

-- Each test can use a different auxiliary direction.
def TripleHit (k : Int) (O A B : Vertex) :=
  ∃ U, UnitVertex U ∧ hit k U O ∧ hit k U A ∧ hit k U B

def FanHit (n : Nat) (k : Int) (O : Vertex) (F : Nat → Vertex) :=
  ∀ i, i≤n → ∀ j, j≤n → TripleHit k O (F i) (F j)

private theorem pos (h : 0<k) (u : hit k P Q) :
    0<det P.num Q.num := reflectPos h (tri (mulPos P.pos Q.pos) u)

private theorem turn_back (e : ¬ 0<det A.num B.num) : 0≤det B.num A.num := by
  have h := negOrder (order e)
  rw [Int.neg_zero,←reverse] at h
  exact h

private theorem anti_det (O A : Vertex) : det (antipode O).num A.num = det A.num O.num := by
  dsimp only [antipode,det]
  rw [timesComm (-_),timesComm (-_),timesNeg,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm]
  rfl

private theorem along (a : 0≤det O.num A.num) (b : 0<det O.num B.num)
    (p : 0≤det O.num P.num) (ab : 0≤det A.num B.num) (bp : 0≤det B.num P.num) :
    0≤det A.num P.num := by
  have t := CircleChart.scale0 a bp
  have r := CircleChart.scale0 p ab
  rw [Int.mul_zero] at t r
  have j := orderJoin t r
  rw [Int.add_zero,plucker] at j
  apply unscale b
  rw [Int.mul_zero]
  exact j

/-- Local patch transitivity also holds for triples that do not contain
the fixed anchor. The only sign cases concern the rational samples. -/
theorem fan_trans (hk : 0<k) (e : TripleHit k O A B) (f : TripleHit k O B P)
    (g : TripleHit k O A P) (ab : 0≤det A.num B.num) (bp : 0≤det B.num P.num) :
    0≤det A.num P.num := by
  obtain ⟨U,_,o,a,b⟩ := e
  obtain ⟨V,_,o',b',p⟩ := f
  obtain ⟨W,_,o'',a'',p''⟩ := g
  have bridge := scan_trans (pos hk a'') (pos hk o'') (pos hk p'')
  have l := scan_trans (pos hk a) (pos hk b) (pos hk o) ab
  have r := scan_trans (pos hk o') (pos hk b') (pos hk p)
  by_cases m : 0<det O.num B.num
  · have t := r (weak m) bp
    by_cases x : 0<det O.num A.num
    · exact along (weak x) m t ab bp
    exact bridge (turn_back x) t
  have s := l (turn_back m)
  by_cases y : 0<det B.num O.num
  · by_cases z : 0<det P.num O.num
    · apply along (O:=antipode O) _ _ _ ab bp
      · rw [anti_det];exact s
      · rw [anti_det];exact y
      rw [anti_det];exact weak z
    exact bridge s (turn_back z)
  exact bridge s (r (turn_back y) bp)


private theorem self (P : Vertex) : 0≤det P.num P.num := by
  rw [det,timesComm P.num.2,diag]
  exact refl _

theorem fan_min (hk : 0<k) (h : FanHit n k O F) :
    ∀ j, j≤n → 0≤det (F (first F n)).num (F j).num := by
  induction n with
  | zero =>
    intro j q
    rw [Nat.eq_zero_of_le_zero q]
    exact self _
  | succ n ih =>
    have r := ih (fun i a j b => h i (Nat.le_succ_of_le a) j (Nat.le_succ_of_le b))
    intro j q
    rw [first]
    split
    next p =>
      rcases Nat.eq_or_lt_of_le q with e|e
      · rw [e];exact p
      exact r _ (Nat.le_of_lt_succ e)
    next p =>
      have w := turn_back (fun z => p (weak z))
      rcases Nat.eq_or_lt_of_le q with e|e
      · rw [e];exact self _
      have a := Nat.le_succ_of_le (first_le F n)
      have b := Nat.le_refl (n+1)
      exact fan_trans hk (h _ b _ a) (h _ a _ q) (h _ b _ q) w (r _ (Nat.le_of_lt_succ e))

theorem fan_gain (p : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k) (h : FanHit n k O F) :
    ∀ j, j≤n → hit (effort k) (pivot n k F) (F j) := by
  intro j l
  obtain ⟨U,u,_,a,b⟩ := h _ (first_le F n) _ l
  exact tilt_gain u (p _ (first_le F n)) hk a b (fan_min hk h j l)

theorem fan_success (p : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k) (h : FanHit n k O F) :
    encloseAll n k F=some (pivot n k F) := by
  have t := (pass_iff (n:=n+1)).mpr (fun j r => fan_gain p hk h j (Nat.le_of_lt_succ r))
  rw [encloseAll,if_pos hk]
  dsimp only
  rw [if_pos t]

#print axioms fan_trans
#print axioms fan_min
#print axioms fan_gain
#print axioms fan_success
end TurnFlux
