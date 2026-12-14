import TurnSharp
set_option autoImplicit false
namespace TurnFlux.Spine
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex)
open RealTurn (Circle)
open TurnPair (det)
variable {P Q A B : Vertex} {k : Int}
variable {n i j l d t : Nat} {X : Vertices} {F : Nat → Vertex}

def pred (n : Nat) (k : Int) (F : Nat → Vertex) (j : Nat) :=
  chooseAt (fun i => checkHit k (F i) (F j)) n

theorem bound (j : Nat) : pred n k F j ≤ n := choose_bound _ _

theorem edge (h : IncomingHit n k F) (v : j≤n) :
    hit k (F (pred n k F j)) (F j) := by
  obtain ⟨i,b,e⟩ := h j v
  have g : someTest (fun i => checkHit k (F i) (F j)) n=true :=
    some_test.mpr ⟨i,b,decide_eq_true e⟩
  unfold hit; exact of_decide_eq_true g

def orbit (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | m+1 => f (orbit f a m)

variable {f : Nat → Nat} {a : Nat}

private theorem plus (f : Nat → Nat) (a m d : Nat) :
    orbit f (orbit f a m) d = orbit f a (m+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg f ih

private theorem extra (h : i≤j) : ∃ d, j=i+d := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,e⟩ := ih
    exact ⟨d+1,congrArg Nat.succ e⟩

theorem orb_bound (b : ∀ i, f i≤n) (u : a≤n) (m : Nat) : orbit f a m≤n := by
  cases m with
  | zero => exact u
  | succ m => exact b _

/-- After n steps in an (n+1)-entry table, the anchor is on a cycle. -/
theorem periodic (b : ∀ i, f i≤n) :
    ∃ d, orbit f (orbit f 0 n) (d+1) = orbit f 0 n := by
  obtain ⟨i,j,e,l,r⟩ := FreeProofAction.PrimeOrbit.pigeon (n+1) (orbit f 0)
    (fun m _ => Nat.succ_le_succ (orb_bound b (Nat.zero_le _) m))
  obtain ⟨d,w⟩ := extra e
  obtain ⟨s,u⟩ := extra (Nat.le_of_lt_succ (Nat.le_trans e l))
  refine ⟨d,?_⟩
  rw [plus,u,Nat.add_assoc,Nat.add_comm s,←Nat.add_assoc,Nat.add_succ,←Nat.succ_add,←w,
    ←plus f 0 j s,r.symm,plus]

-- Two alternatives for each terminal index; no quadruple search.
def pairAt (f : Nat → Nat) (a t : Nat) : Panel × Panel :=
  let l := f t
  let j := f l
  ((a,l,t,a),(a,j,l,t))

def valid (k : Int) (F : Nat → Vertex) (w : Panel) :=
  read4 k F w.1 w.2.1 w.2.2.1 w.2.2.2

def select (k : Int) (F : Nat → Vertex) (f : Nat → Nat) (a t : Nat) :=
  let v := pairAt f a t
  if valid k F v.1 then v.1 else v.2

def scan (n : Nat) (k : Int) (F : Nat → Vertex) : Option Panel :=
  let f := pred n k F
  let a := orbit f 0 n
  let get := select (2*k) F f a
  let t := chooseAt (fun j => valid (2*k) F (get j)) n
  let w := get t
  if valid (2*k) F w then some w else none

def Wins (n : Nat) (k : Int) (F : Nat → Vertex) (f : Nat → Nat) (a : Nat) :=
  ∃ t, t≤n ∧ valid (2*k) F (select (2*k) F f a t)=true

private theorem win3 (u : t≤n) (p : hit (2*k) (F a) (F (f t)))
    (q : hit (2*k) (F (f t)) (F t)) (r : hit (2*k) (F t) (F a)) :
    Wins n k F f a := by
  have v : valid (2*k) F (pairAt f a t).1=true := by
    apply covers_iff.mpr
    intro m e
    rcases up_to_3 e with rfl|rfl|rfl|rfl
    · exact ⟨2,by decide,r⟩
    · exact ⟨0,by decide,p⟩
    · exact ⟨1,by decide,q⟩
    exact ⟨2,by decide,r⟩
  refine ⟨t,u,?_⟩
  rw [select,if_pos v]
  exact v

private theorem win4 (u : t≤n) (p : hit (2*k) (F a) (F (f (f t))))
    (q : hit (2*k) (F (f (f t))) (F (f t))) (r : hit (2*k) (F (f t)) (F t))
    (s : hit (2*k) (F t) (F a)) : Wins n k F f a := by
  refine ⟨t,u,?_⟩
  unfold select
  dsimp only
  split
  next h => exact h
  apply covers_iff.mpr
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact ⟨3,by decide,s⟩
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,q⟩
  exact ⟨2,by decide,r⟩

private theorem impossible (hk : 0<k) (p : hit k A B) (q : hit k B A) : False := by
  have h := negOrder (weak (hit_strict hk p))
  rw [Int.neg_zero,←reverse] at h
  exact noLt h (hit_strict hk q)

private theorem widen (hk : 0<k) (e : hit k A B) : hit (2*k) A B :=
  enlarge_hit hk (enough hk (positive 1)) e

private theorem gap2 (h : hit k Q P) :
    Q.den*P.den+Q.den*P.den ≤ 2*k*det Q.num P.num := by
  rw [slide,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  exact orderJoin h h

theorem compress (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (b : ∀ i, f i≤n) (h : ∀ i, i≤n → hit k (F (f i)) (F i))
    (u : a≤n) (m : Nat) (v : d≤m)
    (p : hit (2*k) (F a) (F (orbit f a d))) : Wins n k F f a := by
  have z := mulPos (positive 1) hk
  induction m generalizing d with
  | zero =>
    have e := Nat.eq_zero_of_le_zero v
    subst d
    exact False.elim (impossible z p p)
  | succ m ih =>
    cases d with
    | zero => exact ih (Nat.zero_le _) p
    | succ d =>
      have g := Nat.le_of_succ_le_succ v
      cases d with
      | zero => exact False.elim (impossible z p (widen hk (h _ u)))
      | succ d =>
        have y := orb_bound b u d
        have w := b (orbit f a d)
        have q := h _ w
        have r := h _ y
        rcases Sharp.separated (c _ w) (c _ y) (c _ u) (gap2 r) with (s|s)|(s|s)
        · exact win3 w p (widen hk q) s
        · exact ih g s
        · exact win4 y p (widen hk q) (widen hk r) s
        exact ih (Nat.le_of_succ_le g) s

theorem success (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (h : covers n k F=true) : (scan n k F).isSome=true := by
  let f := pred n k F
  let a := orbit f 0 n
  have b : ∀ i, f i≤n := bound
  have u : a≤n := orb_bound b (Nat.zero_le _) n
  obtain ⟨d,w⟩ := periodic b
  have r := edge (covers_iff.mp h) (orb_bound b u d)
  change f (orbit f a d) = a at w
  change hit k (F (f (orbit f a d))) _ at r
  rw [w] at r
  have e := compress c hk b (fun _ g => edge (covers_iff.mp h) g) u d (Nat.le_refl _) (widen hk r)
  have t := some_test.mpr e
  unfold scan
  dsimp only
  split
  · exact rfl
  next l => exact False.elim (l t)

private theorem selected_bound (b : ∀ i, f i≤n) (u : a≤n) (v : t≤n) :
    let w := select k F f a t
    w.1≤n ∧ w.2.1≤n ∧ w.2.2.1≤n ∧ w.2.2.2≤n := by
  unfold select
  dsimp only
  split
  · exact ⟨u,b _,v,u⟩
  exact ⟨u,b _,b _,v⟩

theorem readback {w : Panel} (g : scan n k F=some w) :
    w.1≤n ∧ w.2.1≤n ∧ w.2.2.1≤n ∧ w.2.2.2≤n ∧ valid (2*k) F w=true := by
  unfold scan at g
  dsimp only at g
  split at g
  next e =>
    cases g
    have z := selected_bound (k:=2*k) (F:=F) (f:=pred n k F) (a:=orbit (pred n k F) 0 n)
        bound (orb_bound bound (Nat.zero_le _) n) (choose_bound
          (fun j => valid (2*k) F (select (2*k) F (pred n k F) (orbit (pred n k F) 0 n) j)) n)
    exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2,e⟩
  contradiction

theorem sound {w : Panel} (c : ∀ i, i≤n → Circle (X i)) (hk : 0<k)
    (s : Frame n X (2*k) F) (g : scan n k F=some w) : Cert n X w := by
  obtain ⟨i,j,l,d⟩ := w
  obtain ⟨u,v,r,z,e⟩ := readback g
  have b : ∀ m, m≤3 → four i j l d m≤n := by
    intro m h
    rcases up_to_3 h with rfl|rfl|rfl|rfl
    · exact u
    · exact v
    · exact r
    exact z
  exact ⟨u,v,r,z,(miss_iff (fun m t => c _ (b _ t))).mp
    (covers_ok (mulPos (positive 1) hk) (fun m t => s _ (b _ t)) e)⟩

#print axioms edge
#print axioms periodic
#print axioms readback
#print axioms sound
#print axioms compress
#print axioms success
#eval (scan 3 1 axes,scan 2 1 axes,scan 4 8 walk)
end TurnFlux.Spine

