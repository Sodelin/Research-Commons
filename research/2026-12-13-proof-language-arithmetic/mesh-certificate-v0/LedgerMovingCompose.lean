import LedgerPanelMoving
set_option autoImplicit false
namespace LedgerMovingCompose
open ModulusZone (Value)
open AdjacentSplice (Same plus)
open LedgerOverlayTrail (Board)
open LedgerPaddingRebase (join)
open LedgerPanelMoving (Entry Readout LateReceipt)
open RelationalTail (Sep split Supply Cauchy Lower Upper)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic

structure Frame where
  A : Board
  B : Board
  C : Board
  u : Value
  v : Value

def ab (f : Frame) : Entry := ⟨⟨f.A,f.B⟩,f.u⟩
def bc (f : Frame) : Entry := ⟨⟨f.B,f.C⟩,f.v⟩
def ac (f : Frame) : Entry := ⟨⟨f.A,f.C⟩,plus f.u f.v⟩

abbrev Frames := Nat → Frame → Prop
def view (P : Frames) (project : Frame → Entry) : Readout :=
  fun n e => ∃ f, P n f ∧ e=project f

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (plus x z) (plus y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩

private theorem add_comm (x y : Value) : Same (plus x y) (plus y x) := by
  change (x.v*y.d+y.v*x.d)*(y.d*x.d)=(y.v*x.d+x.v*y.d)*(x.d*y.d)
  rw [comm (x.v*y.d),timesComm y.d x.d]

private theorem near_shift {k : Int} {x y : Value} (t : Value) (h : Near k x y) :
    Near k (plus x t) (plus y t) :=
  ⟨fun p=>h.1 ((shiftSep _ _ _ _).mp p),fun p=>h.2 ((shiftSep _ _ _ _).mp p)⟩

theorem near_sum {k : Int} {x y u v : Value} (h : Near (2*k) x u) (g : Near (2*k) y v) :
    Near k (plus x y) (plus u v) := by
  have h' := near_shift y h
  have g' := near_shift u g
  have t : Near (2*k) (plus u y) (plus u v) :=
    ⟨fun a=>g'.1 (GaugeReplay.carrySep (add_comm u y) (add_comm u v) a),
     fun a=>g'.2 (GaugeReplay.carrySep (add_comm u v) (add_comm u y) a)⟩
  exact ⟨fun a=>(split a (plus u y)).elim h'.1 t.1,
    fun a=>(split a (plus u y)).elim t.2 h'.2⟩

/-- Each edge has its own eventual cutoff. Only the actual middle table
    inside the selected triple is shared; no marginal has to converge. -/
theorem compose {P : Frames} (h : LateReceipt (view P ab)) (g : LateReceipt (view P bc)) :
    LateReceipt (view P ac) := by
  intro k kp
  have tk := mulPos (positive 1) kp
  obtain ⟨n,x⟩ := h _ tk
  obtain ⟨m,y⟩ := g _ tk
  refine ⟨n+m,?_⟩
  rintro i ii t ⟨f,p,rfl⟩
  obtain ⟨a,l,u⟩ := x i (Nat.le_trans (Nat.le_add_right _ _) ii) (ab f) ⟨f,p,rfl⟩
  obtain ⟨b,r,v⟩ := y i (Nat.le_trans (Nat.le_add_left _ _) ii) (bc f) ⟨f,p,rfl⟩
  exact ⟨plus a b,join l r,near_sum u v⟩

theorem completed {P : Frames} (h : LateReceipt (view P ab)) (g : LateReceipt (view P bc))
    (s : Supply (LedgerPanelMoving.left (view P ac)))
    (c : Cauchy (LedgerPanelMoving.left (view P ac))) (p : Value) :
    Supply (LedgerPanelMoving.adjusted (view P ac)) ∧
    Cauchy (LedgerPanelMoving.adjusted (view P ac)) ∧
    (Lower (LedgerPanelMoving.left (view P ac)) p ↔ Lower (LedgerPanelMoving.adjusted (view P ac)) p) ∧
    (Upper (LedgerPanelMoving.left (view P ac)) p ↔ Upper (LedgerPanelMoving.adjusted (view P ac)) p) :=
  LedgerPanelMoving.completed s c (compose h g) p

#print axioms near_sum
#print axioms compose
#print axioms completed
end LedgerMovingCompose
