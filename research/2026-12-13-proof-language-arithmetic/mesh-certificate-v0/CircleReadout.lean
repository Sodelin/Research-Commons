import CircleNorm
set_option autoImplicit false
namespace CircleCartesian
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late Cauchy Supply Family)
open CutHost (Point rat)
open WindowSlope (le area)
open MovingWindow (atom)
open CircleChart (X Y sq point nonneg scale0 trans inversePoint stock_pos)
open CircleCompletion (Valid Domain Snap)
open SimplePole (mag)
variable {A B T U : Point} {x y t r s u v : Value} {a b d k n : Int}


open CircleChart (nn Cap vertex sq_le)
open CircleCompletion (move trim sample Weak)

private theorem small  {d a b : Int} (hd : 0<d)
    (h : Cap (a*k) (b*k) (1*d)) : ¬ d ≤ 2*k*a := by
  intro g
  have r := orderJoin (refl (sq (a*k))) (nn (b*k))
  rw [Int.add_zero] at r
  have q := h.2
  rw [Int.one_mul] at q
  have t : sq (4*(a*k)) ≤ sq d := by
    have c := tri (scale (show (0:Int)<16 from positive 15) r) q
    unfold sq
    rw [show (16:Int)=4*4 from rfl] at c
    unfold sq at c
    simp only [slide,switch,timesComm] at c ⊢
    exact c
  have z := sq_le (weak hd) t
  have w := ltScale hd (show (1:Int)<2 by decide)
  rw [timesComm _ 1,Int.one_mul,timesComm d] at w
  have e := scale (positive 1) g
  rw [←slide,←slide,show (Int.ofNat (1+1)*2:Int)=4 from rfl,slide,timesComm k] at e
  exact noLt (tri e z) w

theorem proj_gap (hk : 0<k) (a : Snap (2*(8*k)) T x) (b : Snap (2*(8*k)) T y) :
    (¬Sep (2*k) (point x).1 (point y).1) ∧ (¬Sep (2*k) (point x).2 (point y).2) := by
  have f := move 0 hk a b
  change Cap ((X y*mag x-X x*mag y)*k) ((Y y*mag x-Y x*mag y)*k) (1*(mag y*mag x)) at f
  rw [timesComm (mag y) (mag x)] at f
  have d := mulPos (SimplePole.pos x) (SimplePole.pos y)
  exact ⟨small d f,small d ⟨f.1,by rw [comm];exact f.2⟩⟩

theorem all_inputs (e : Chart A B T) (hk : 0<k) (a : Snap (2*(8*k)) T t) :
    Match k A B t := by
  have b : 0<2*k := mulPos (positive 1) hk
  have w : 2*k ≤ 2*(8*k) := by
    have z := rightScale hk (show (1:Int)≤8 by decide)
    rw [Int.one_mul] at z
    exact scale (positive 1) z
  obtain ⟨u,h,_,p,q⟩ := e.2 _ (tri b w)
  have l := proj_gap hk a h
  have r := proj_gap hk h a
  have v : Valid t := ⟨a.1,a.2.1⟩
  exact ⟨v,adjust (trim b w p) (projection_valid v).1 ⟨l.1,r.1⟩,
    adjust (trim b w q) (projection_valid v).2 ⟨l.2,r.2⟩⟩

private theorem separate {x y : Value} (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have t := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at t
  exact t

theorem admissible (e : ∀ k : Int, 0<k → ∃ t, Snap k A t) : Domain A := by
  have below : ¬ A.U (atom 0) := by
    intro a
    obtain ⟨p,q,r⟩ := A.core.right _ a
    have h := mulPos p.pos (atom 0).pos
    obtain ⟨t,l,_,_,z,v,d⟩ := e _ h
    exact d (CutMesh.left h (weak (CutAudit.separated A.core v r)) (CutMesh.right h l (separate q)))
  have above : ¬ A.L (atom 1) := by
    intro a
    obtain ⟨p,q,r⟩ := A.core.left _ a
    have h := mulPos (atom 1).pos p.pos
    obtain ⟨t,_,l,⟨z,v,d⟩,_⟩ := e _ h
    exact d (CutMesh.left h l (CutMesh.right h (weak (CutAudit.separated A.core r v)) (separate q)))
  refine ⟨⟨fun p a => (A.core.locate p _ a).resolve_right below,?_⟩,
    ⟨?_,fun p a => (A.core.locate _ p a).resolve_left above⟩⟩
  · intro p a
    by_cases h : (atom 0).v*p.d<p.v*(atom 0).d
    · exact h
    exact False.elim (below (CutAudit.up A.core (order h) a))
  intro p a
  by_cases h : p.v*(atom 1).d<(atom 1).v*p.d
  · exact h
  exact False.elim (above (CutAudit.down A.core (order h) a))

theorem intrinsic : Unit A B ↔ Domain A ∧ Domain B ∧ Norm A B := by
  refine ⟨fun e => ⟨admissible ?_,admissible ?_,norm_limit e⟩,
    fun h => of_norm h.1 h.2.1 h.2.2⟩
  · intro k hk
    obtain ⟨_,_,p,_⟩ := dense.mp e k hk
    exact ⟨_,p⟩
  intro k hk
  obtain ⟨_,_,_,p⟩ := dense.mp e k hk
  exact ⟨_,p⟩

def Readout (A B T : Point) := Domain T ∧
  ∀ k : Int, 0<k → ∀ t, Snap (2*(8*k)) T t → Match k A B t

theorem readout : Readout A B T ↔ Chart A B T := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun e => ⟨e.1,fun _ hk _ => all_inputs e hk⟩⟩
  intro k hk
  have d := rightScale hk (show (1:Int)≤2*8 by decide)
  rw [Int.one_mul,slide] at d
  obtain ⟨t,g⟩ := sample h.1 (tri hk d)
  exact ⟨t,trim hk d g,h.2 _ hk t g⟩

theorem full_range :
    (Domain A ∧ Domain B ∧ Norm A B) ↔
    ∃ T, Readout A B T ∧ ∀ U, Readout A B U → CutHost.Same T U := by
  constructor
  · intro h
    have f := realize (intrinsic.mpr h)
    exact ⟨_,readout.mpr f,fun _ g => unique f (readout.mp g)⟩
  rintro ⟨T,h,_⟩
  exact intrinsic.mp (coverage.mpr ⟨T,readout.mp h⟩)

#print axioms proj_gap
#print axioms all_inputs
#print axioms admissible
#print axioms intrinsic
#print axioms readout
#print axioms full_range
end CircleCartesian
