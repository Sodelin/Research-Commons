import TurnCycle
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

abbrev Indices := Nat × Nat × Nat
def InRange (n : Nat) (w : Indices) := w.1≤n ∧ w.2.1≤n ∧ w.2.2≤n
def Witness (n : Nat) (k : Int) (F : Nat → Vertex) (w : Indices) :=
  InRange n w ∧ Circuit k (F w.1) (F w.2.1) (F w.2.2)

def backtrack (F : Nat → Vertex) (j : Nat) : Nat → Indices
  | 0 => (0,0,j)
  | n+1 =>
    let a := first F n
    if 0≤det (F a).num (F (n+1)).num then backtrack F j n
    else if 0≤det (F a).num (F j).num then (n+1,a,j)
    else backtrack F j n

private theorem grow {w : Indices} (p : Witness n k F w) : Witness (n+1) k F w :=
  ⟨⟨Nat.le_succ_of_le p.1.1,Nat.le_succ_of_le p.1.2.1,Nat.le_succ_of_le p.1.2.2⟩,p.2⟩

private theorem self (P : Vertex) : 0≤det P.num P.num := by
  rw [det,timesComm P.num.2,diag]
  exact refl _

theorem backtrack_ok (hk : 0<k) (p : AllPairs n k F) (l : i≤n)
    (v : ¬0≤det (F (first F n)).num (F i).num) :
    Witness n (effort k) F (backtrack F i n) := by
  induction n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero l] at v
    exact False.elim (v (self _))
  | succ n ih =>
    have g : AllPairs n k F := fun i a j b => p i (Nat.le_succ_of_le a) j (Nat.le_succ_of_le b)
    have y : i≤n := by
      rcases Nat.eq_or_lt_of_le l with h|h
      · rw [h,first] at v
        split at v
        next t => exact False.elim (v t)
        exact False.elim (v (self _))
      exact Nat.le_of_lt_succ h
    rw [backtrack]
    rw [first] at v
    by_cases h : 0≤det (F (first F n)).num (F (n+1)).num
    · rw [if_pos h] at v ⊢
      exact grow (ih g y v)
    rw [if_neg h] at v ⊢
    split
    next e =>
      have m := Nat.le_succ_of_le (first_le F n)
      have r := Nat.le_refl (n+1)
      have w := negOrder (order (fun z => h (weak z)))
      rw [Int.neg_zero,←reverse] at w
      exact ⟨⟨r,m,l⟩,robust hk (p _ r _ m) (p _ m _ l) (p _ l _ r) w e v⟩
    next e => exact grow (ih g y e)

def failure (F : Nat → Vertex) (n : Nat) :=
  search (fun j => decide (¬0≤det (F (first F n)).num (F j).num)) (n+1)

private theorem small (p : Nat → Bool) (n : Nat) : search p (n+1)≤n := by
  induction n with
  | zero => rw [search];split <;> exact Nat.le_refl _
  | succ n ih =>
    rw [search]
    split
    · exact Nat.le_refl _
    exact Nat.le_succ_of_le ih

private theorem found (p : Nat → Bool) (h : i<n) (e : p i=true) : p (search p n)=true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [search]
    split
    next t => exact t
    next t =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with w|w
      · exact False.elim (t (w ▸ e))
      exact ih w


def traceCycle (n : Nat) (F : Nat → Vertex) : Indices := backtrack F (failure F n) n

theorem trace_ok (hk : 0<k) (p : AllPairs n k F) (f : ∀ i, i≤n → UnitVertex (F i))
    (a : encloseAll n k F=none) : Witness n (effort k) F (traceCycle n F) := by
  let g := fun j => decide (¬0≤det (F (first F n)).num (F j).num)
  apply backtrack_ok hk p (small g n)
  intro t
  have r (j : Nat) (l : j≤n) : 0≤det (F (first F n)).num (F j).num := by
    by_cases e : 0≤det (F (first F n)).num (F j).num
    · exact e
    exact False.elim (of_decide_eq_true (found g (Nat.succ_le_succ l) (decide_eq_true e)) t)
  have u (j : Nat) (l : j≤n) : hit (effort k) (pivot n k F) (F j) := by
    obtain ⟨U,e,x,y⟩ := p _ (first_le F n) _ l
    exact tilt_gain e (f _ (first_le F n)) hk x y (r j l)
  have h := (pass_iff (n:=n+1)).mpr (fun j q => u j (Nat.le_of_lt_succ q))
  rw [encloseAll,if_pos hk] at a
  dsimp only at a
  rw [if_pos h] at a
  contradiction

def checkHit (k : Int) (A B : Vertex) := decide (A.den*B.den≤k*det A.num B.num)

def checkCycle (n : Nat) (k : Int) (F : Nat → Vertex) (w : Indices) : Bool :=
  decide (w.1≤n) && (decide (w.2.1≤n) && (decide (w.2.2≤n) &&
  (checkHit k (F w.1) (F w.2.1) && (checkHit k (F w.2.1) (F w.2.2) &&
   checkHit k (F w.2.2) (F w.1)))))

private theorem both (x y : Bool) : (x && y) = true ↔ x=true ∧ y=true := by
  cases x
  · exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h.1⟩
  exact ⟨fun t => ⟨rfl,t⟩,fun t => t.2⟩

private theorem hit_iff : checkHit k A B=true ↔ hit k A B := by
  unfold checkHit hit
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem checked_cycle {w : Indices} : checkCycle n k F w=true ↔ Witness n k F w := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := (both _ _).mp h
    obtain ⟨c,d⟩ := (both _ _).mp b
    obtain ⟨e,g⟩ := (both _ _).mp d
    obtain ⟨x,y⟩ := (both _ _).mp g
    obtain ⟨z,t⟩ := (both _ _).mp y
    exact ⟨⟨of_decide_eq_true a,of_decide_eq_true c,of_decide_eq_true e⟩,
      hit_iff.mp x,hit_iff.mp z,hit_iff.mp t⟩
  rintro ⟨⟨a,b,c⟩,x,y,z⟩
  exact (both _ _).mpr ⟨decide_eq_true a,(both _ _).mpr ⟨decide_eq_true b,
    (both _ _).mpr ⟨decide_eq_true c,(both _ _).mpr ⟨hit_iff.mpr x,
       (both _ _).mpr ⟨hit_iff.mpr y,hit_iff.mpr z⟩⟩⟩⟩⟩

abbrev Verdict := Sum Vertex Indices

/-- Report a common reference or an oriented triangle of indices.
An absent answer makes no geometric claim. -/
def inspect (n : Nat) (k : Int) (F : Nat → Vertex) : Option Verdict :=
  match encloseAll n k F with
  | some U => some (.inl U)
  | none =>
    let w := traceCycle n F
    if checkCycle n (effort k) F w then some (.inr w) else none

theorem returns (hk : 0<k) (p : AllPairs n k F) (f : ∀ i, i≤n → UnitVertex (F i)) :
    ∃ v, inspect n k F=some v := by
  cases h : encloseAll n k F with
  | some U => exact ⟨.inl U,by rw [inspect,h]⟩
  | none =>
    have t := checked_cycle.mpr (trace_ok hk p f h)
    exact ⟨.inr (traceCycle n F),by rw [inspect,h];dsimp only;rw [if_pos t]⟩

#print axioms backtrack_ok
#print axioms trace_ok
#print axioms checked_cycle
#print axioms returns
end TurnFlux
