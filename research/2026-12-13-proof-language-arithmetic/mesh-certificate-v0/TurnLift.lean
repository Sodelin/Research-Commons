import TurnGroup

/-! Quarter-turn lifts. The only admissible nontrivial steps are along
adjacent cardinal vertices. No antipodal jump, angle oracle, or sampling
assumption. Paths are finite certificates; the two readings are independent. -/
set_option autoImplicit false
namespace QuarterLift
open PairArithmetic SignedOrderCore
open ChartChord (Site SameSite)
open CircleChart (Vertex UnitVertex)
open RealTurn (Circle embed embedded mul closed)

inductive Dir where | E | N | W | S
open Dir

def ccw : Dir → Dir
  | E => N | N => W | W => S | S => E

-- Cut immediately AFTER s, in the counterclockwise direction.
def crosses : Dir → Dir → Int
  | E,E | N,N | W,W | S,S => 1
  | _,_ => 0

def rank : Dir → Dir → Int
  | E,N | N,W | W,S | S,E => 0
  | E,W | N,S | W,E | S,N => 1
  | E,S | N,E | W,N | S,W => 2
  | _,_ => 3

inductive Walk : Dir → Dir → Type
  | stay (a : Dir) : Walk a a
  | up (a : Dir) : Walk a (ccw a)
  | down (a : Dir) : Walk (ccw a) a
  | join {a b c : Dir} : Walk a b → Walk b c → Walk a c
open Walk

variable {a b c d : Dir}

def rev {a b : Dir} : Walk a b → Walk b a
  | stay u => stay u
  | up u => down u
  | down u => up u
  | join p q => join (rev q) (rev p)

def signed {a b : Dir} : Walk a b → Int
  | stay _ => 0
  | up _ => 1
  | down _ => -1
  | join p q => signed p + signed q

def flux (s : Dir) {a b : Dir} : Walk a b → Int
  | stay _ => 0
  | up u => crosses s u
  | down u => -crosses s u
  | join p q => flux s p + flux s q

theorem balance (s : Dir) (p : Walk a b) :
    signed p = rank s b - rank s a + 4 * flux s p := by
  induction p with
  | stay x => rw [diag]; rfl
  | up x => cases s <;> cases x <;> rfl
  | down x => cases s <;> cases x <;> rfl
  | join p q hp hq =>
    rw [signed, flux, hp, hq, shuffle, close, distribute]

private theorem cancel4 {x y : Int} (e : 4*x = 4*y) : x = y :=
  anti (unscale (positive 3) (show 4*x ≤ 4*y by rw [e]; exact SignedOrderCore.refl _))
       (unscale (positive 3) (show 4*y ≤ 4*x by rw [e]; exact SignedOrderCore.refl _))

theorem closed_balance (s : Dir) (p : Walk a a) :
    signed p = 4 * flux s p := by
  rw [balance s p, diag, comm 0, Int.add_zero]

theorem cut_independent (s t : Dir) (p : Walk a a) : flux s p = flux t p :=
  cancel4 ((closed_balance s p).symm.trans (closed_balance t p))

theorem same_lift (s : Dir) (p q : Walk a b) :
    flux s p = flux s q ↔ signed p = signed q := by
  rw [balance s p, balance s q]
  constructor
  · intro h; rw [h]
  intro h
  have g := congrArg (fun x => x + -(rank s b - rank s a)) h
  dsimp only at g
  rw [comm (rank s b - rank s a), asc, inverse, Int.add_zero,
      comm (rank s b - rank s a), asc, inverse, Int.add_zero] at g
  exact cancel4 g

theorem concat (s : Dir) (p : Walk a b) (q : Walk b c) :
    flux s (join p q) = flux s p + flux s q := rfl

theorem reversal (s : Dir) (p : Walk a b) : flux s (rev p) = -flux s p := by
  induction p with
  | stay _ => rfl
  | up _ => rfl
  | down _ => rw [rev, flux, flux, Int.neg_neg]
  | join p q hp hq => rw [rev, flux, flux, hp, hq, flipSum, comm]

theorem cyclic (s t : Dir) (p : Walk a b) (q : Walk b a) :
    flux s (join p q) = flux t (join q p) := by
  rw [cut_independent s t, concat, concat, comm]

-- A local signed-displacement certificate suffices in every compatible context.
theorem replace (s : Dir) (l : Walk a b) (p q : Walk b c) (r : Walk c d)
    (h : signed p = signed q) :
    flux s (join (join l p) r) = flux s (join l (join q r)) := by
  rw [concat, concat, concat, concat, (same_lift s p q).2 h, asc]

theorem erase_excursion (s : Dir) (l : Walk a b) (p : Walk b c) (r : Walk b d) :
    flux s (join l (join (join p (rev p)) r)) = flux s (join l r) := by
  rw [concat, concat, concat, concat, reversal, inverse, comm 0, Int.add_zero]

def lap : Walk E E := join (join (up E) (up N)) (join (up W) (up S))

theorem lap_flux (s : Dir) : flux s lap = 1 :=
  (cut_independent s S lap).trans rfl

-- Completed-circle semantics, with no distinguished global zero angle.
def vertex : Dir → Vertex
  | E => RealTurn.one
  | N => ⟨(0,1),1,positive 0⟩
  | W => ⟨(-1,0),1,positive 0⟩
  | S => ⟨(0,-1),1,positive 0⟩

theorem unit (a : Dir) : UnitVertex (vertex a) := by cases a <;> rfl

def Space := {P : Site // Circle P}
def mark (a : Dir) : Space := ⟨embed (vertex a),embedded (unit a)⟩
def rot (P : Space) (u : Dir) : Space := ⟨mul P.property (mark u).property,
  closed P.property (mark u).property⟩

def run {a b : Dir} : Walk a b → Space → Space
  | stay _, P => P
  | up _, P => rot P N
  | down _, P => rot P S
  | join p q, P => run q (run p P)

def agree (P Q : Space) : Prop := SameSite P.val Q.val

theorem refl (P : Space) : agree P P :=
  ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem trans {P Q R : Space} (p : agree P Q) (q : agree Q R) : agree P R :=
  ⟨fun x => ⟨(p.1 x).1.trans (q.1 x).1,(p.1 x).2.trans (q.1 x).2⟩,
   fun x => ⟨(p.2 x).1.trans (q.2 x).1,(p.2 x).2.trans (q.2 x).2⟩⟩

theorem step (P R : Space) (x y z : Dir) (h : agree P (rot R x))
    (g : TurnPair.product (vertex x) (vertex y) = vertex z) :
    agree (rot P y) (rot R z) := by
  have v : agree (rot (mark x) y) (mark z) := by
    have t := RealTurn.rational (unit x) (unit y)
    rw [g] at t
    exact t
  exact trans (Q := rot (rot R x) y)
    (RealTurn.congruent _ _ _ _ h (refl (mark y)))
    (trans (Q := ⟨_,closed R.property (rot (mark x) y).property⟩)
      (RealTurn.associative R.property (mark x).property (mark y).property)
      (RealTurn.congruent _ _ _ _ (refl R) v))

theorem landing (R : Space) (p : Walk a b) (P : Space) (h : agree P (rot R a)) :
    agree (run p P) (rot R b) := by
  induction p generalizing P with
  | stay _ => exact h
  | up x => exact step P R x N (ccw x) h (by cases x <;> rfl)
  | down x => exact step P R (ccw x) S x h (by cases x <;> rfl)
  | join p q hp hq => exact hq _ (hp _ h)

theorem returns (P : Space) (p : Walk E E) : agree (run p P) P := by
  have h : agree (rot P E) P := RealTurn.identity P.property
  have k : agree P (rot P E) :=
    ⟨fun x => ⟨(h.1 x).1.symm,(h.1 x).2.symm⟩,
     fun x => ⟨(h.2 x).1.symm,(h.2 x).2.symm⟩⟩
  exact trans (landing P p P k) h

theorem no_endpoint_reader (P : Space) (s : Dir) :
    ¬ ∃ f : Space → Int, (∀ Q R, agree Q R → f Q = f R) ∧
      ∀ p : Walk E E, f (run p P) = flux s p := by
  rintro ⟨f,congr,reads⟩
  have g := (reads lap).symm.trans ((congr _ _ (returns P lap)).trans (reads (stay E)))
  rw [lap_flux] at g
  exact (show (1:Int) ≠ 0 from by decide) g

def laps : Nat → Walk E E
  | 0 => stay E
  | n+1 => join (laps n) lap

theorem laps_flux (s : Dir) (n : Nat) : flux s (laps n) = Int.ofNat n := by
  induction n with
  | zero => rfl
  | succ n h => rw [laps, concat, h, lap_flux]; rfl

def turns : Int → Walk E E
  | .ofNat n => laps n
  | .negSucc n => rev (laps (n+1))

theorem turns_flux (s : Dir) (n : Int) : flux s (turns n) = n := by
  cases n with
  | ofNat n => exact laps_flux s n
  | negSucc n => rw [turns, reversal, laps_flux]; rfl

-- All possible integral lifts of any *reachable* end orientation, at any seam.
theorem fiber (P : Space) (s : Dir) (p : Walk E b) (n : Int) :
    ∃ q : Walk E b, agree (run q P) (run p P) ∧ flux s q = n := by
  let q := join (turns (n - flux s p)) p
  have h : agree (rot P E) P := RealTurn.identity P.property
  have k : agree P (rot P E) :=
    ⟨fun x => ⟨(h.1 x).1.symm,(h.1 x).2.symm⟩,
     fun x => ⟨(h.2 x).1.symm,(h.2 x).2.symm⟩⟩
  have t := landing P p P k
  refine ⟨q, trans (landing P q P k) ?_, ?_⟩
  · exact ⟨fun x => ⟨(t.1 x).1.symm,(t.1 x).2.symm⟩,
           fun x => ⟨(t.2 x).1.symm,(t.2 x).2.symm⟩⟩
  · unfold q
    rw [concat, turns_flux, Int.sub_eq_add_neg, asc, comm (-flux s p), inverse, Int.add_zero]

end QuarterLift
#print axioms QuarterLift.balance
#print axioms QuarterLift.closed_balance
#print axioms QuarterLift.cut_independent
#print axioms QuarterLift.same_lift
#print axioms QuarterLift.concat
#print axioms QuarterLift.reversal
#print axioms QuarterLift.cyclic
#print axioms QuarterLift.replace
#print axioms QuarterLift.erase_excursion
#print axioms QuarterLift.lap_flux
#print axioms QuarterLift.unit
#print axioms QuarterLift.refl
#print axioms QuarterLift.trans
#print axioms QuarterLift.step
#print axioms QuarterLift.landing
#print axioms QuarterLift.returns
#print axioms QuarterLift.no_endpoint_reader
#print axioms QuarterLift.laps_flux
#print axioms QuarterLift.turns_flux
#print axioms QuarterLift.fiber
