import BernsteinNamedCompact2150
import GaugeBar
set_option autoImplicit false
namespace CoefficientPole.BernsteinDyadicCenter2155
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Family Late Sep mid)
open SignedOrderCore PairArithmetic
open NamedContinuity (Center)
open MetricChart (Close)
open NamedGraph (constant)
open GaugeBar (Branch)

variable {a b x y z : Value} {l r : Nat → Value}

theorem trans (p : le x y) (q : le y z) : le x z := by
  have f := scale z.pos p
  have g := scale x.pos q
  apply unscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

theorem halves (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

theorem ordered (H : Branch a b l r) (AB : le a b) (i : Nat) : le (l i) (r i) := by
  induction i with
  | zero => rw [H.1,H.2.1];exact AB
  | succ i ih =>
    rcases H.2.2 i with ⟨P,Q⟩|⟨P,Q⟩ <;> rw [P,Q]
    · exact (halves ih).1
    · exact (halves ih).2

theorem nested (H : Branch a b l r) (AB : le a b) {i j : Nat} (I : i≤j) :
    le (l i) (l j) ∧ le (r j) (r i) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero I]; exact ⟨refl _,refl _⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le I with E|P
    · rw [E]; exact ⟨refl _,refl _⟩
    obtain ⟨A,D⟩ := ih (Nat.le_of_lt_succ P)
    obtain ⟨L,R⟩ := halves (ordered H AB j)
    rcases H.2.2 j with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
    · exact ⟨A,trans R D⟩
    · exact ⟨trans A L,D⟩

def name (l r : Nat → Value) : Family := fun i x => le (l i) x ∧ le x (r i)

theorem late_bounds (H : Branch a b l r) (AB : le a b) {i : Nat}
    (X : Late (name l r) i x) : name l r i x := by
  obtain ⟨j,J,L,R⟩ := X
  obtain ⟨P,Q⟩ := nested H AB J
  exact ⟨trans P L,trans R Q⟩

private theorem sep_lt (h : lt x y) : Sep (x.d*y.d) x y := by
  have j := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at j
  exact j

theorem center (H : Branch a b l r) (AB : le a b) : Center a b (name l r) := by
  refine ⟨fun n => ⟨l n,n,Nat.le_refl _,refl _,ordered H AB n⟩,?_,?_,?_⟩
  · intro k K
    obtain ⟨i,W⟩ := GaugeBar.narrow H k
    exact ⟨i,fun _ _ X Y S =>
      W (CutMesh.right K (late_bounds H AB X).2 (CutMesh.left K (late_bounds H AB Y).1 S))⟩
  · intro t T
    refine ⟨t.d*a.d,mulPos t.pos a.pos,0,fun u U => ?_⟩
    have V := (late_bounds H AB U).1
    rw [H.1] at V
    exact CutMesh.right (mulPos t.pos a.pos) V (sep_lt T)
  · intro t T
    refine ⟨b.d*t.d,mulPos b.pos t.pos,0,fun u U => ?_⟩
    have V := (late_bounds H AB U).2
    rw [H.2.1] at V
    exact CutMesh.left (mulPos b.pos t.pos) V (sep_lt T)

/-- Every rational in one sufficiently narrow branch cell is near the
    branch's entire named limit, even on a degenerate parent interval. -/
theorem cell_close (H : Branch a b l r) (AB : le a b) {k : Int} (K : 0<k) :
    ∃ i, ∀ t, name l r i t → Close k (name l r) (constant t) := by
  obtain ⟨i,W⟩ := GaugeBar.narrow H k
  refine ⟨i,fun t T => ⟨i,?_⟩⟩
  rintro u v U ⟨j,J,rfl⟩
  have B := late_bounds H AB U
  exact ⟨fun S => W (CutMesh.right K T.2 (CutMesh.left K B.1 S)),
    fun S => W (CutMesh.right K B.2 (CutMesh.left K T.1 S))⟩

#print axioms center
#print axioms cell_close
end CoefficientPole.BernsteinDyadicCenter2155
