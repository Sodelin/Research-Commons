import TurnPeak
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

def Incoming (n : Nat) (X : Vertices) :=
  ∀ i, i≤n → ∃ j, j≤n ∧ Positive (X j) (X i)

def EveryMiss (n : Nat) (X : Vertices) :=
  ∀ U, Circle U → ∃ i, i≤n ∧ Positive (X i) U

theorem incoming_tail (h : Incoming n X) :
    Eventually (fun k => ∀ F, Frame n X k F → IncomingHit n k F) := by
  let p (i : Nat) (k : Int) := ∀ F, Frame n X k F → ∃ j, j≤n ∧ hit k (F j) (F i)
  have t (i : Nat) (e : i≤n) : Eventually (p i) := by
    obtain ⟨j,l,q⟩ := h i e
    obtain ⟨m,g,r⟩ := eventually_hit q
    exact ⟨m,g,fun k v F f => ⟨j,l,r k v _ _ (f j l) (f i e)⟩⟩
  obtain ⟨m,g,r⟩ := finite_tail (p:=p) t
  exact ⟨m,g,fun k l F f i e => r k l i e F f⟩

theorem uniform_miss (h : Incoming n X) :
    Eventually (fun k => ∀ F, Frame n X (stock k) F →
      ∀ U, UnitVertex U → ∃ i, i≤n ∧ hit (stock k) (F i) U) := by
  obtain ⟨m,g,r⟩ := incoming_tail h
  refine ⟨m,g,?_⟩
  intro k l F f U u
  have hk : 0<k := tri g l
  have w := orderJoin (enough hk (positive 1)) (weak (positive 0))
  rw [Int.add_zero] at w
  exact cover_stock (fun i e => (f i e).1) hk (r k l F (fun i e => trimSample hk w (f i e))) u

theorem miss_iff (c : ∀ j, j≤n → Circle (X j)) : Incoming n X ↔ EveryMiss n X := by
  constructor
  · intro h S s
    obtain ⟨k,hk,w⟩ := uniform_miss h
    have t : 0<stock k := orderJoin (weak (mulPos (positive 1) hk)) (refl _)
    obtain ⟨F,l⟩ := sample_all (n+1) X (fun j q => c j (Nat.le_of_lt_succ q)) _ (ChartOrder.prec t)
    obtain ⟨U,u⟩ := RealTurn.dense s _ (ChartOrder.prec t)
    obtain ⟨i,e,r⟩ := w k (refl _) F (fun j q => l j (Nat.succ_le_succ q)) _ u.1
    exact ⟨i,e,realize t (l i (Nat.succ_le_succ e)) u r⟩
  exact fun h i e => h _ (c i e)

theorem no_common (c : ∀ j, j≤n → Circle (X j)) (h : Incoming n X) : ¬Joint n X := by
  rintro ⟨S,s,q⟩
  obtain ⟨i,e,r⟩ := (miss_iff c).mp h S s
  exact Bool.noConfusion (exclusive s (c i e) (i:=false) (j:=true) r (q i e))

def someTest (p : Nat → Bool) (n : Nat) := p (search p (n+1))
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



theorem some_test {p : Nat → Bool} : someTest p n=true ↔ ∃ i, i≤n ∧ p i=true :=
  ⟨fun h => ⟨_,small _ _,h⟩,by rintro ⟨_,q,u⟩;exact found _ (Nat.succ_le_succ q) u⟩

def uncovered (n : Nat) (k : Int) (F : Nat → Vertex) (j : Nat) :=
  !(someTest (fun i => checkHit k (F i) (F j)) n)

def candidate (n : Nat) (k : Int) (F : Nat → Vertex) :=
  search (uncovered n k F) (n+1)

def covers (n : Nat) (k : Int) (F : Nat → Vertex) :=
  !(uncovered n k F (candidate n k F))

theorem covers_iff : covers n k F=true ↔ IncomingHit n k F := by
  constructor
  · intro h j l
    let p := fun i => checkHit k (F i) (F j)
    have t : someTest p n=true := by
      cases e : someTest p n with
      | true => rfl
      | false =>
        have w : uncovered n k F j=true := by
          change (!someTest p n)=true
          rw [e];rfl
        have y := found _ (Nat.succ_le_succ l) w
        unfold covers candidate at h
        rw [y] at h
        contradiction
    obtain ⟨i,e,w⟩ := some_test.mp t
    unfold p checkHit at w
    refine ⟨i,e,?_⟩
    unfold hit
    exact of_decide_eq_true w
  intro t
  obtain ⟨i,e,w⟩ := t _ (small (uncovered n k F) n)
  have g : checkHit k (F i) (F (candidate n k F))=true := by
    unfold checkHit
    unfold hit at w
    exact decide_eq_true w
  have b := (some_test (p:=fun j => checkHit k (F j) (F (candidate n k F)))).mpr ⟨i,e,g⟩
  rw [covers,uncovered,b];rfl

theorem covers_ok (hk : 0<k) (f : Frame n X k F) (t : covers n k F=true) :
    Incoming n X := by
  intro i e
  obtain ⟨j,l,p⟩ := covers_iff.mp t i e
  exact ⟨j,l,realize hk (f j l) (f i e) p⟩

theorem covered (c : ∀ j, j≤n → Circle (X j)) :
    EveryMiss n X ↔ ∃ k F, 0<k ∧ Frame n X k F ∧ covers n k F=true := by
  constructor
  · intro h
    obtain ⟨k,l,r⟩ := incoming_tail ((miss_iff c).mpr h)
    obtain ⟨F,t⟩ := sample_all (n+1) X (fun j q => c j (Nat.le_of_lt_succ q)) _ (ChartOrder.prec l)
    have g : Frame n X k F := fun i e => t i (Nat.succ_le_succ e)
    exact ⟨k,F,l,g,covers_iff.mpr (r k (refl _) F g)⟩
  rintro ⟨k,F,l,g,v⟩
  exact (miss_iff c).mp (covers_ok l g v)

theorem fallback (h : covers n k F=false) :
    candidate n k F≤n ∧ ∀ i, i≤n → ¬hit k (F i) (F (candidate n k F)) := by
  refine ⟨small _ _,?_⟩
  intro i e t
  have g : checkHit k (F i) (F (candidate n k F))=true := by
    unfold checkHit
    unfold hit at t
    exact decide_eq_true t
  have b := (some_test (p:=fun j => checkHit k (F j) (F (candidate n k F)))).mpr ⟨i,e,g⟩
  rw [covers,uncovered,b] at h
  contradiction

-- Each requested scale has a vertex witnessing approximate closed support.
-- No limiting choice of vertex or simultaneous weak signs is asserted.
def ApproxClosed (n : Nat) (X : Vertices) :=
  ∀ k, 0<k → ∀ F, Frame n X k F → ∃ j, j≤n ∧ ∀ i, i≤n → ¬hit k (F i) (F j)

theorem boundary_iff (c : ∀ j, j≤n → Circle (X j)) :
    ¬EveryMiss n X ↔ ApproxClosed n X := by
  constructor
  · intro h k hk F t
    cases g : covers n k F with
    | true => exact False.elim (h ((covered c).mpr ⟨k,F,hk,t,g⟩))
    | false => exact ⟨_,fallback g⟩
  intro h p
  obtain ⟨k,F,l,g,v⟩ := (covered c).mp p
  obtain ⟨j,e,q⟩ := h k l F g
  obtain ⟨i,r,t⟩ := covers_iff.mp v j e
  exact q _ r t

#print axioms incoming_tail
#print axioms uniform_miss
#print axioms miss_iff
#print axioms no_common
#print axioms some_test
#print axioms covers_iff
#print axioms covers_ok
#print axioms covered
#print axioms fallback
#print axioms boundary_iff
end TurnFlux
