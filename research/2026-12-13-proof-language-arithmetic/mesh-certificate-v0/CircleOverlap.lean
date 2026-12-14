import CircleLLPO
set_option autoImplicit false
namespace CircleChoice
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open MixedMesh (stage)
open CutHost (Point)

def idle := input (fun _ => none)
def event (n : Nat) (b : Bool) : Nat → Option Bool := fun i =>
  if i=n then some b else none

theorem event_quiet (n : Nat) (b : Bool) (m : Nat) (e : m≤n) :
    scan (event n b) m=none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scan,ih (Nat.le_of_succ_le e)]
    unfold event
    rw [if_neg (Nat.ne_of_lt e)]
    rfl

theorem event_fire (n : Nat) (b : Bool) :
    scan (event n b) (n+1)=some (n,b) := by
  rw [scan,event_quiet n b n (Nat.le_refl _)]
  unfold event
  rw [if_pos rfl]
  rfl

theorem collision (n : Nat) (b : Bool) :
    ∃ c : Input, (∀ i, i≤n → c.v i=idle.v i) ∧ ∀ a, Side c.vertical a → a=b := by
  refine ⟨input (event n b),?_,force (event_fire n b)⟩
  intro i e
  have s : scan (fun _ => none) i=none := by
    induction i with
    | zero => rfl
    | succ i h => rw [scan,h (Nat.le_of_succ_le e)]; rfl
  change path (event n b) i=path (fun _ => none) i
  unfold path
  rw [s,event_quiet n b i e]

theorem discontinuous (F : Input → Bool) (good : ∀ c, Side c.vertical (F c)) (n : Nat) :
    ∃ c : Input, (∀ i, i≤n → c.v i=idle.v i) ∧ F c ≠ F idle := by
  obtain ⟨c,p,h⟩ := collision n (!F idle)
  refine ⟨c,p,?_⟩
  intro e
  have g := h _ (good c)
  rw [e] at g
  cases a : F idle <;> rw [a] at g <;> cases g

-- A single observation gives a positive, overlapping sign certificate.
-- True means above -1/(n+1), false means below +1/(n+1).
def approx (x : Value) : Bool := decide (0≤x.v)
def Soft (n : Nat) (X : Point) (a : Bool) :=
  if a then X.L ⟨-1,stage n,SignedOrderCore.positive n⟩
  else X.U ⟨1,stage n,SignedOrderCore.positive n⟩

theorem soft {s : Nat → Value} (f : Fast s) (n : Nat) :
    Soft n (limit s f) (approx (s n)) := by
  let t := s n
  have k := SignedOrderCore.positive n
  by_cases e : 0≤(s n).v
  · unfold Soft approx
    rw [if_pos (decide_eq_true e)]
    apply (positive f _).mpr
    refine ⟨n,?_⟩
    change stage n*t.d ≤ stage n*(t.v*stage n- -1*t.d)
    apply scale k
    have r := rightScale k e
    rw [zeroTimes] at r
    have q := orderJoin r (refl t.d)
    rw [comm 0,Int.add_zero] at q
    rw [timesComm (-1),timesNeg,timesComm t.d 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_neg]
    exact q
  unfold Soft approx
  rw [if_neg (fun p => e (of_decide_eq_true p))]
  apply (negative f _).mpr
  refine ⟨n,?_⟩
  change t.d*stage n ≤ stage n*(1*t.d-t.v*stage n)
  rw [timesComm t.d,Int.one_mul]
  apply scale k
  have r := negOrder (rightScale k (order (fun l => e (weak l))))
  rw [zeroTimes,Int.neg_zero] at r
  have q := orderJoin (refl t.d) r
  rw [Int.add_zero] at q
  exact q

def sample (c : Input) (n : Nat) :=
  (approx (first (c.v n)),approx (second (c.v n)))

theorem overlap (c : Input) (n : Nat) :
    Soft n c.horizontal (sample c n).1 ∧ Soft n c.vertical (sample c n).2 :=
  ⟨soft c.fx n,soft c.fy n⟩

#print axioms collision
#print axioms discontinuous
#print axioms soft
#print axioms overlap
#eval sample idle 10
#eval sample (input (event 10 false)) 10
#eval sample (input (event 10 false)) 11
end CircleChoice
