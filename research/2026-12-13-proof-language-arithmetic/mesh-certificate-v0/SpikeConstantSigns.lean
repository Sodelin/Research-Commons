import SpikeChanges
import SpikeEnds
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point less rat)
open RateGate (Ready)
open RealGrid (score Tagged)
open WindowSlope (area)
open MovingWindow (atom)
open MixedMesh (stage)
open RelationalTail (Late Lower Upper Sep)
open SignedOrderCore PairArithmetic
open AdjacentSplice (delta)

private theorem stage_room (k : Int) (h : 0 < k) : ∃ m, k≤stage m := by
  obtain ⟨n,rfl⟩ := oneRep h
  exact ⟨n,refl _⟩

theorem constant_lower {F : Data} {X Y A B : Point} {p : Value}
    (d : ∀ T Z, Tagged X T Y → F T Z → ¬less Z A ∧ ¬less B Z)
    (a : Lower (score X Y A) p) : Lower (ordinary F X Y) p := by
  obtain ⟨k,hk,n,l⟩ := a
  have h₂ := mulPos (positive 1) hk
  have h₄ := mulPos (positive 1) h₂
  obtain ⟨m,e⟩ := stage_room _ h₄
  refine ⟨_,h₄,m,?_⟩
  intro v hv
  obtain ⟨S,g,i,t⟩ := at_stage hv
  have o := (Stair.constant_box g d).1
  obtain ⟨j,u⟩ := o.bound _ h₂
  obtain ⟨x,lx⟩ := o.lo.1 (n+j)
  obtain ⟨y,ly⟩ := o.hi.1 (j+i)
  have sep := (RelationalTail.split (l _ (RelationalTail.lower_cutoff (Nat.le_add_right _ _) lx)) y).resolve_right
    (u _ _ (RelationalTail.lower_cutoff (Nat.le_add_left _ _) lx) (RelationalTail.lower_cutoff (Nat.le_add_right _ _) ly))
  exact (RelationalTail.split sep v).resolve_right
    (RationalProgram.clip h₄ e (t _ (RelationalTail.lower_cutoff (Nat.le_add_left _ _) ly))).1

theorem constant_upper {F : Data} {X Y A B : Point} {p : Value}
    (d : ∀ T Z, Tagged X T Y → F T Z → ¬less Z A ∧ ¬less B Z)
    (a : Upper (score X Y B) p) : Upper (ordinary F X Y) p := by
  obtain ⟨k,hk,n,l⟩ := a
  have h₂ := mulPos (positive 1) hk
  have h₄ := mulPos (positive 1) h₂
  obtain ⟨m,e⟩ := stage_room _ h₄
  refine ⟨_,h₄,m,?_⟩
  intro v hv
  obtain ⟨S,g,i,t⟩ := at_stage hv
  have o := (Stair.constant_box g d).2
  obtain ⟨j,u⟩ := o.bound _ h₂
  obtain ⟨x,lx⟩ := o.hi.1 (n+j)
  obtain ⟨y,ly⟩ := o.lo.1 (j+i)
  have sep := (RelationalTail.split (l _ (RelationalTail.lower_cutoff (Nat.le_add_right _ _) lx)) y).resolve_left
    (u _ _ (RelationalTail.lower_cutoff (Nat.le_add_right _ _) ly) (RelationalTail.lower_cutoff (Nat.le_add_left _ _) lx))
  exact (RelationalTail.split sep v).resolve_left
    (RationalProgram.clip h₄ e (t _ (RelationalTail.lower_cutoff (Nat.le_add_left _ _) ly))).2

private theorem fixed_score (a b c : Value) (n : Nat) :
    Late (score (rat a) (rat b) (rat c)) n (area a b c) :=
  ⟨n,Nat.le_refl _,a,b,c,RealGrid.fixed _ _,RealGrid.fixed _ _,RealGrid.fixed _ _,rfl⟩

private theorem box {F : Data} {X Y C : Point}
    (h : ∀ T Z, Tagged X T Y → F T Z → CutHost.Same Z C) :
    ∀ T Z, Tagged X T Y → F T Z → ¬less Z C ∧ ¬less C Z := by
  intro T Z t u
  have e := h _ _ t u
  exact ⟨fun ⟨p,u,l⟩ => C.core.apart p l (e p |>.2.mp u),
    fun ⟨p,u,l⟩ => C.core.apart p (e p |>.1.mp l) u⟩

theorem positive_constant {F : Data} {a b c : Value}
    (w : Ready (ordinary F (rat a) (rat b))) (o : lt a b) (h : 0<c.v)
    (eq : ∀ T Z, Tagged (rat a) T (rat b) → F T Z → CutHost.Same Z (rat c)) :
    less origin (integral w) := by
  let z := area a b c
  have zpos : 0<z.v := mulPos ((gap _ _).mp o) h
  have s : Sep z.d (atom 0) z := by
    change (1:Int)*z.d ≤ z.d*(z.v*1-0*z.d)
    rw [Int.one_mul,timesComm z.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg]
    change z.d ≤ z.d*(z.v+0)
    rw [Int.add_zero]
    have e := scale z.pos (show (1:Int)≤z.v from zpos)
    rw [timesComm z.d 1,Int.one_mul] at e
    exact e
  have k := mulPos (positive 1) z.pos
  obtain ⟨n,g⟩ := (RealGrid.weight (rat a) (rat b) (rat c)).2 _ k
  exact CutHost.left.mpr
    (constant_lower (box eq) ⟨_,k,n,fun x t =>
      (RelationalTail.split s x).resolve_right (g _ _ (fixed_score a b c n) t)⟩)

theorem negative_constant {F : Data} {a b c : Value}
    (w : Ready (ordinary F (rat a) (rat b))) (o : lt a b) (h : c.v<0)
    (eq : ∀ T Z, Tagged (rat a) T (rat b) → F T Z → CutHost.Same Z (rat c)) :
    less (integral w) origin := by
  let z := area a b c
  have zp : 0<delta b a := (gap _ _).mp o
  have zpos : 0< -z.v := by
    change 0< -(delta b a*c.v)
    rw [←timesNeg]
    exact mulPos zp (by have a := (gap _ _).mp h; rw [Int.sub_eq_add_neg,comm 0,Int.add_zero] at a; exact a)
  have s : Sep z.d z (atom 0) := by
    change z.d*1 ≤ z.d*(0*z.d-z.v*1)
    rw [timesComm z.d 1,Int.one_mul,timesComm z.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,comm 0,Int.add_zero]
    have e := scale z.pos (show (1:Int)≤ -z.v from zpos)
    rw [timesComm z.d 1,Int.one_mul] at e
    exact e
  have k := mulPos (positive 1) z.pos
  obtain ⟨n,g⟩ := (RealGrid.weight (rat a) (rat b) (rat c)).2 _ k
  exact CutHost.right.mpr
    (constant_upper (box eq) ⟨_,k,n,fun x t =>
      (RelationalTail.split s x).resolve_left (g _ _ t (fixed_score a b c n))⟩)

#print axioms constant_lower
#print axioms constant_upper
#print axioms positive_constant
#print axioms negative_constant
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
