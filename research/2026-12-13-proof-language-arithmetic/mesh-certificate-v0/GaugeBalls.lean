import GaugeFiniteAtlas
set_option autoImplicit false
namespace GaugeBalls
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic GaugeConnectivity GaugeFiniteAtlas
open WindowSlope (le)
open AdjacentSplice (Same Sat)
variable {a b t x : Value} {R : Value → Nat → Prop} {n m : Nat}

def Finite (a b : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∃ N : Nat, ∃ T : Nat → Value, ∃ M : Nat → Nat, ∀ x, le a x → le x b →
    ∃ i, i<N ∧ le a (T i) ∧ le (T i) b ∧ R (T i) (M i) ∧ Ball n (M i) (T i) x

private theorem negLE (v w : Int) : (¬ w≤v) ↔ v<w := by
  constructor
  · intro h
    by_cases e : v<w
    · exact e
    exact False.elim (h (order e))
  exact fun h p => noLt p h

private theorem tilt (x y z : Int) : x-z<y ↔ x-y<z := by
  have e : y-(x-z) = z-(x-y) := by
    rw [Int.sub_eq_add_neg (a:=y),Int.sub_eq_add_neg (a:=z),
      diff,diff,Int.sub_eq_add_neg,Int.sub_eq_add_neg,←asc,←asc,comm y z]
  exact (gap _ _).trans (e ▸ (gap (x-y) z).symm)

private theorem up (x y z : Int) : x < y+z ↔ x-y<z := by
  have e : (y+z)-x = z-(x-y) := by
    rw [Int.sub_eq_add_neg (a:=z),diff,Int.sub_eq_add_neg,
      Int.sub_eq_add_neg,←asc,comm z y]
  exact (gap _ _).trans (e ▸ (gap (x-y) z).symm)

def low (t : Value) (i : Int) (p : 0<i) : Value :=
  ⟨i*t.v-t.d,i*t.d,mulPos p t.pos⟩
def high (t : Value) (i : Int) (p : 0<i) : Value :=
  ⟨i*t.v+t.d,i*t.d,mulPos p t.pos⟩

theorem interval {i : Int} (p : 0<i) :
    Inside (low t i p) (high t i p) x ↔ ((¬Sep i x t) ∧ ¬Sep i t x) := by
  change ((i*t.v-t.d)*x.d < x.v*(i*t.d) ∧ x.v*(i*t.d)<(i*t.v+t.d)*x.d) ↔
    ((¬x.d*t.d≤i*(t.v*x.d-x.v*t.d)) ∧ ¬t.d*x.d≤i*(x.v*t.d-t.v*x.d))
  rw [subTimes,distributeLeft,slide,switch x.v,
    timesSub,timesSub,timesComm x.d t.d]
  exact and_congr ((tilt _ _ _).trans (negLE _ _).symm)
    ((up _ _ _).trans (negLE _ _).symm)

def index (n m : Nat) := if Int.ofNat n+1 < Int.ofNat m+1 then m else n

private theorem promote {i k : Int} (p : 0<i) (h : i≤k) (e : Sep i a b) :
    Sep k a b :=
  tri e (rightScale ((gap _ _).mp (RelationalTail.pos p e)) h)

theorem chart :
    Inside (low t _ (positive (index n m))) (high t _ (positive (index n m))) x ↔
    Ball n m t x := by
  apply (interval _).trans
  unfold index
  by_cases h : Int.ofNat n+1 < Int.ofNat m+1
  · rw [if_pos h]
    exact ⟨fun p => ⟨⟨fun e => p.1 (promote (positive n) (weak h) e),p.1⟩,
      ⟨fun e => p.2 (promote (positive n) (weak h) e),p.2⟩⟩,
      fun p => ⟨p.1.2,p.2.2⟩⟩
  rw [if_neg h]
  exact ⟨fun p => ⟨⟨p.1,fun e => p.1 (promote (positive m) (order h) e)⟩,
    ⟨p.2,fun e => p.2 (promote (positive m) (order h) e)⟩⟩,
    fun p => ⟨p.1.1,p.2.1⟩⟩

theorem intervals (c : Finite a b R n) : Intervals a b R n := by
  obtain ⟨N,T,M,q⟩ := c
  refine ⟨N,fun i => low (T i) _ (positive (index n (M i))),
    fun i => high (T i) _ (positive (index n (M i))),?_⟩
  intro x ax xb
  obtain ⟨i,hi,l,r,g,w⟩ := q _ ax xb
  exact ⟨i,hi,chart.mpr w,_,_,l,r,g,fun _ e => chart.mp e⟩

theorem cover {G : Value → Value → Prop} (ab : le a b) (c : ∀ n, Finite a b R n)
    (rb : ∃ m, R b m)
    (stable : ∀ x y m, R x m → Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, Sat G x y) :
    GaugeWindow.Cover G a b R :=
  GaugeFiniteAtlas.cover ab (fun n => intervals (c n)) rb stable s

#print axioms interval
#print axioms chart
#print axioms intervals
#print axioms cover
end GaugeBalls
