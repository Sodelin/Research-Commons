import SpikeConstantSigns
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point less rat)
open RateGate (Ready)
open RealGrid (score Tagged)
open WindowSlope (area)
open RelationalTail (Late Lower Upper Sep)
open SignedOrderCore PairArithmetic

private theorem ratScore (a b c : Value) (n : Nat) :
    Late (score (rat a) (rat b) (rat c)) n (area a b c) :=
  ⟨n,Nat.le_refl _,a,b,c,RealGrid.fixed _ _,RealGrid.fixed _ _,RealGrid.fixed _ _,rfl⟩

private theorem separated {p q : Value} (h : lt p q) :
    RelationalTail.Sep (p.d*q.d) p q := by
  unfold RelationalTail.Sep
  have s := scale (mulPos p.pos q.pos) (show (1:Int) ≤ q.v*p.d-p.v*q.d from (gap _ _).mp h)
  rw [timesComm (p.d*q.d) 1,Int.one_mul] at s
  exact s

theorem rational_constant_lower {a b c p : Value} (h : lt p (area a b c)) :
    Lower (score (rat a) (rat b) (rat c)) p := by
  have k := mulPos p.pos (area a b c).pos
  have j := mulPos (positive 1) k
  obtain ⟨n,g⟩ := (RealGrid.weight (rat a) (rat b) (rat c)).2 _ j
  exact ⟨_,j,n,fun x t =>
    (RelationalTail.split (separated h) x).resolve_right (g _ _ (ratScore a b c n) t)⟩

theorem rational_constant_upper {a b c p : Value} (h : lt (area a b c) p) :
    Upper (score (rat a) (rat b) (rat c)) p := by
  have k := mulPos (area a b c).pos p.pos
  have j := mulPos (positive 1) k
  obtain ⟨n,g⟩ := (RealGrid.weight (rat a) (rat b) (rat c)).2 _ j
  exact ⟨_,j,n,fun x t =>
    (RelationalTail.split (separated h) x).resolve_left (g _ _ t (ratScore a b c n))⟩

/-- Exact area, even when legal tags are sparse and their
ordinate representations are only semantically equal. -/
theorem rational_constant_exact {F : Data} {a b c : Value}
    (w : Ready (ordinary F (rat a) (rat b)))
    (eq : ∀ T Z, Tagged (rat a) T (rat b) → F T Z → CutHost.Same Z (rat c)) :
    CutHost.Same (integral w) (rat (area a b c)) := by
  have d (T Z : Point) (t : Tagged (rat a) T (rat b)) (u : F T Z) :
      ¬less Z (rat c) ∧ ¬less (rat c) Z := by
    have e := eq T Z t u
    exact ⟨fun ⟨p,x,y⟩ => (rat c).core.apart _ y ((e p).2.mp x),
      fun ⟨p,x,y⟩ => (rat c).core.apart _ ((e p).1.mp y) x⟩
  apply CutHost.tight
  · rintro ⟨p,u,l⟩
    exact (integral w).core.apart p (constant_lower d (rational_constant_lower l)) u
  · rintro ⟨p,u,l⟩
    exact (integral w).core.apart p l (constant_upper d (rational_constant_upper u))

#print axioms rational_constant_lower
#print axioms rational_constant_upper
#print axioms rational_constant_exact
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
