import TurnChange
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site SameSite)
open RealTurn (Circle Sample embed)
open CircleChart (Vertex)
variable {P Q R S T : Site} {a b c d i j : Bool}
variable {n : Nat} {X Y : Vertices} {f g u v : SignRow}

def extend (S T : Site) (X : Vertices) : Vertices
  | 0 => S
  | 1 => T
  | j+2 => X j

/-- The reference rays need not be comparable. Find a rational third ray
avoiding them and every vertex, with all strict side witnesses. -/
theorem bridge (a : Route n X u) (s : Circle S) (t : Circle T) :
    ∃ j, j≤n+3 ∧ ∃ h : SignRow, Transverse n X (embed (ray (n+3) j)) h ∧
      ∃ i k, Side (embed (ray (n+3) j)) S i ∧ Side (embed (ray (n+3) j)) T k := by
  have c (j : Nat) (l : j<n+3) : Circle (extend S T X j) := by
    cases j with
    | zero => exact s
    | succ j =>
      cases j with
      | zero => exact t
      | succ j => exact a.1 j (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ l)))
  obtain ⟨j,r,z,h,q⟩ := avoid _ _ c
  refine ⟨j,r,fun i => h (i+2),⟨z,fun i l => q (i+2) ?_⟩,h 0,h 1,q _ ?_,q _ ?_⟩
  · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ l))
  · exact Nat.zero_lt_succ _
  exact Nat.succ_le_succ (Nat.zero_lt_succ _)

theorem independent (a : Route n X u) (s : Transverse n X S f) (t : Transverse n X T g)
    (z : SameSite (X 0) (X n)) : flux u f n = flux u g n := by
  obtain ⟨_,_,_,h,_,_,x,y⟩ := bridge a s.1 t.1
  exact (close_change a h s z x).symm.trans (close_change a h t z y)

def Alike (n : Nat) (X Y : Vertices) := ∀ j, j≤n → SameSite (X j) (Y j)
theorem recode (a : Route n X u) (b : Route n Y v) (s : Transverse n X S f)
    (t : Transverse n Y T g) (z : SameSite (X 0) (X n)) (e : Alike n X Y) :
    flux u f n=flux v g n := by
  have t' : Transverse n X T g := by
    refine ⟨t.1,?_⟩
    intro j l
    have r : SameSite T T := ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
    obtain ⟨x,y⟩ := e j l
    have m : SameSite (Y j) (X j) :=
      ⟨fun p => ⟨(x p).1.symm,(x p).2.symm⟩,fun p => ⟨(y p).1.symm,(y p).2.symm⟩⟩
    exact move r m (t.2 j l)
  rw [independent a s t' z]
  have d (j : Nat) (l : j<n) : u j=v j :=
    exclusive (b.1 j (Nat.le_of_lt l)) (b.1 _ l) (move (e j (Nat.le_of_lt l)) (e _ l) (a.2 _ l)) (b.2 _ l)
  have r (m : Nat) (l : m≤n) : flux u g m=flux v g m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [flux,flux,ih (Nat.le_of_succ_le l),d m l]
  exact r n (Nat.le_refl _)

def Count (n : Nat) (X : Vertices) (z : Int) :=
  ∃ u S f, Route n X u ∧ Transverse n X S f ∧ flux u f n = z

theorem unique {x y : Int} (a : Count n X x) (b : Count n Y y)
    (z : SameSite (X 0) (X n)) (e : Alike n X Y) : x=y := by
  obtain ⟨_,_,_,p,r,rfl⟩ := a
  obtain ⟨_,_,_,q,s,rfl⟩ := b
  exact recode p q r s z e

def axis (n : Nat) (A : Nat → Vertex) := ray (n+1) (pick (n+1) A)
def score (n : Nat) (u : SignRow) (A : Nat → Vertex) :=
  flux u (fun j => mark (axis n A) (A j)) n

/-- Given oriented strict edges and one sufficiently accurate unit snapshot
per vertex, the ray and all vertex sides are computed, not passed as arguments. -/
theorem run (a : Route n X u) (A : Nat → Vertex)
    (p : ∀ j, j≤n → Sample (precision (threshold (n+1))) (X j) (A j)) :
    Count n X (score n u A) := by
  refine ⟨u,embed (axis n A),fun j => mark (axis n A) (A j),a,
    ⟨RealTurn.embedded (certified _ _),?_⟩,rfl⟩
  intro j h
  exact sound (n:=n+1) (X:=X) (fun i t => p i (Nat.le_of_lt_succ t)) (Nat.succ_le_succ h)

theorem total (a : Route n X u) (z : SameSite (X 0) (X n)) :
    ∃ x, Count n X x ∧ ∀ y, Count n X y → y=x := by
  obtain ⟨A,p⟩ := sample_all (n+1) X (fun j h => a.1 j (Nat.le_of_lt_succ h))
      _ (ChartOrder.prec (threshold_pos (n+1)))
  have c := run a A (fun j h => p j (Nat.succ_le_succ h))
  exact ⟨_,c,fun _ t => unique t c z
    (fun _ _ => ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩)⟩

#print axioms bridge
#print axioms independent
#print axioms recode
#print axioms unique
#print axioms run
#print axioms total
end TurnFlux
