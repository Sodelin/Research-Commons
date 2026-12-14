import TurnFour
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


abbrev Panel := Nat × Nat × Nat × Nat
def chooseAt (p : Nat → Bool) (n : Nat) := search p (n+1)

theorem choose_bound (p : Nat → Bool) (n : Nat) : chooseAt p n≤n := by
  unfold chooseAt
  induction n with
  | zero => rw [search]; split <;> exact Nat.le_refl _
  | succ n ih =>
    rw [search]; split
    · exact Nat.le_refl _
    exact Nat.le_succ_of_le ih

def read4 (k : Int) (F : Nat → Vertex) (i j l d : Nat) :=
  covers 3 k (fun r => F (four i j l d r))

def hunt (n : Nat) (p : Nat → Nat → Nat → Nat → Bool) : Option Panel :=
  let a := fun i j l => someTest (p i j l) n
  let b := fun i j => someTest (a i j) n
  let c := fun i => someTest (b i) n
  let i := chooseAt c n
  let j := chooseAt (b i) n
  let l := chooseAt (a i j) n
  let d := chooseAt (p i j l) n
  if p i j l d then some (i,j,l,d) else none

theorem hunt_ok {p : Nat → Nat → Nat → Nat → Bool}
    (h : hunt n p=some (i,j,l,d)) : i≤n ∧ j≤n ∧ l≤n ∧ d≤n ∧ p i j l d=true := by
  unfold hunt at h
  dsimp only at h
  split at h
  next e =>
    cases h
    exact ⟨choose_bound _ _,choose_bound _ _,choose_bound _ _,choose_bound _ _,e⟩
  contradiction

theorem hunt_all {p : Nat → Nat → Nat → Nat → Bool}
    (u : i≤n) (v : j≤n) (w : l≤n) (z : d≤n) (e : p i j l d=true) :
    (hunt n p).isSome=true := by
  let a := fun i j l => someTest (p i j l) n
  let b := fun i j => someTest (a i j) n
  let c := fun i => someTest (b i) n
  have t : someTest c n=true :=
    some_test.mpr ⟨i,u,some_test.mpr ⟨j,v,some_test.mpr ⟨l,w,some_test.mpr ⟨d,z,e⟩⟩⟩⟩
  unfold hunt
  dsimp only
  split
  · exact rfl
  next g => exact False.elim (g t)

def panel (n : Nat) (k : Int) (F : Nat → Vertex) := hunt n (read4 k F)

def Cert (n : Nat) (X : Vertices) (w : Panel) :=
  w.1≤n ∧ w.2.1≤n ∧ w.2.2.1≤n ∧ w.2.2.2≤n ∧
  EveryMiss 3 (fun r => X (four w.1 w.2.1 w.2.2.1 w.2.2.2 r))

private theorem bound4 (u : i≤n) (v : j≤n) (w : l≤n) (z : d≤n) :
    ∀ r, r≤3 → four i j l d r≤n := by
  intro r e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact u
  · exact v
  · exact w
  exact z

theorem panel_ok {p : Panel} (c : ∀ i, i≤n → Circle (X i))
    (hk : 0<k) (f : Frame n X k F) (g : panel n k F=some p) : Cert n X p := by
  obtain ⟨i,j,l,d⟩ := p
  obtain ⟨u,v,w,z,e⟩ := hunt_ok g
  have h := bound4 u v w z
  exact ⟨u,v,w,z,(miss_iff (fun r b => c _ (h r b))).mp (covers_ok hk (fun r b => f _ (h r b)) e)⟩

theorem panel_tail (c : ∀ i, i≤n → Circle (X i)) (e : EveryMiss n X) :
    Eventually (fun k => ∀ F, Frame n X k F → (panel n k F).isSome=true) := by
  obtain ⟨i,j,l,d,u,v,w,z,t⟩ := selected c (shorten c e)
  have h := bound4 u v w z
  obtain ⟨m,p,q⟩ := incoming_tail ((miss_iff (fun r b => c _ (h r b))).mpr t)
  refine ⟨m,p,?_⟩
  intro k a F f
  apply hunt_all u v w z
  exact covers_iff.mpr (q k a _ (fun r b => f _ (h r b)))

theorem panel_iff (c : ∀ i, i≤n → Circle (X i)) :
    EveryMiss n X ↔ ∃ k F p, 0<k ∧ Frame n X k F ∧ panel n k F=some p := by
  constructor
  · intro e
    obtain ⟨m,q,r⟩ := panel_tail c e
    obtain ⟨F,l⟩ := sample_all (n+1) X (fun j t => c j (Nat.le_of_lt_succ t)) _ (ChartOrder.prec q)
    have h : Frame n X m F := fun i t => l i (Nat.succ_le_succ t)
    have b := r m (refl _) F h
    cases g : panel n m F with
    | none => rw [g] at b; contradiction
    | some x => exact ⟨_,_,x,q,h,g⟩
  rintro ⟨k,F,p,q,h,g⟩
  obtain ⟨u,v,w,z,t⟩ := panel_ok c q h g
  exact selection_miss (b:=3) ⟨_,bound4 u v w z,t⟩

#print axioms choose_bound
#print axioms hunt_ok
#print axioms hunt_all
#print axioms panel_ok
#print axioms panel_tail
#print axioms panel_iff
#eval (panel 3 1 axes,panel 2 1 axes,panel 4 8 walk)
end TurnFlux
