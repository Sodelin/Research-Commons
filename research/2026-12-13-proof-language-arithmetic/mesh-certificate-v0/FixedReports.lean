import LeastCount
import AdmittedWindow
set_option autoImplicit false
namespace RationalProgram.Fixed
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open MixedMesh (stage)
open FreeSeam (Block)
variable {l r : Value}


def cells (a b : Value) (f : Form) (k : Int) := stage (index a b (resolution a b f (reserve k)))
def approx (a b : Value) (f : Form) (k : Int) (x y : Value) :=
  if x.v*y.d < y.v*x.d then quadrature x y (index a b (resolution a b f (reserve k))) f
  else atom 0

private theorem positive_rate (ab : lt a b) (h : Safe a b f) (hk : 0<k) :
    0<resolution a b f (reserve k) :=
  resolves ab h (mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) hk))))

theorem fixed_size (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Counted (graph f) (resolution a b f (reserve k)) x y (approx a b f k x y) (cells a b f k) := by
  have t := positive_rate ab h hk
  rw [approx,if_pos (show x.v*y.d < y.v*x.d from xy)]
  exact count_run xy _ (interior t ax yb (optimal ab t).1.2) f

theorem budget_tight (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (g : Counted G (resolution a b f (reserve k)) a b v n) :
    cells a b f k ≤ n := lower_bound ab (positive_rate ab h hk) g

theorem admits (ab : lt a b) (h : Safe a b f) (hk : 0<k) (x y : Value) :
    Admits a b f (reserve k) x y (approx a b f k x y) := by
  refine ⟨fun ax xy yb => erase_count (fixed_size ab h hk ax xy yb),?_⟩
  intro t
  rw [approx,if_neg (show ¬ x.v*y.d < y.v*x.d from t)]

theorem certified (ab : lt a b) (c : verify a b s f=true) (hk : 0<k)
    (e : Span a b X Y) (p : Snap X (accuracy a b f k) l x) (q : Snap Y (accuracy a b f k) y r) :
    Bracket k hk (approx a b f k x y) (readings (graph f) a b X Y) :=
  represented ab (sound c) hk (full a b f) e p q (admits ab (sound c) hk x y)

-- For the shorter actual core one may also choose its own minimum.
def localSum (a b : Value) (f : Form) (k : Int) (x y : Value) :=
  if x.v*y.d < y.v*x.d then quadrature x y (index x y (resolution a b f (reserve k))) f
  else atom 0

theorem local_budget (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    let J := resolution a b f (reserve k)
    Counted (graph f) J x y (localSum a b f k x y) (stage (index x y J)) ∧
    stage (index x y J) ≤ cells a b f k ∧
    ∀ H v n, Counted H J x y v n → stage (index x y J) ≤ n := by
  have t := positive_rate ab h hk
  obtain ⟨l,g⟩ := minimize xy t f
  rw [localSum,if_pos (show x.v*y.d < y.v*x.d from xy)]
  exact ⟨l,g _ _ _ (fixed_size ab h hk ax xy yb),g⟩

theorem local_admits (ab : lt a b) (h : Safe a b f) (hk : 0<k) (x y : Value) :
    Admits a b f (reserve k) x y (localSum a b f k x y) := by
  refine ⟨fun ax xy yb => erase_count (local_budget ab h hk ax xy yb).1,?_⟩
  intro t
  rw [localSum,if_neg (show ¬ x.v*y.d < y.v*x.d from t)]

open RelationalTail (Late lower_cutoff)

def Report (a b : Value) (f : Form) (X Y : Point) (k : Int) (v : Value) :=
  ∃ l x y r, Snap X (accuracy a b f k) l x ∧ Snap Y (accuracy a b f k) y r ∧
    v=approx a b f k x y

def Left (a b : Value) (f : Form) (X Y : Point) (p : Value) :=
  ∃ k, 0<k ∧ ∃ v, Report a b f X Y k v ∧ Sep k p v
def Right (a b : Value) (f : Form) (X Y : Point) (p : Value) :=
  ∃ k, 0<k ∧ ∃ v, Report a b f X Y k v ∧ Sep k v p

theorem exists_report (h : Safe a b f) (hk : 0<k) (X Y : Point) :
    ∃ v, Report a b f X Y k v := by
  have ac := exact_precision h hk
  obtain ⟨l,x,c⟩ := available X ac
  obtain ⟨y,r,d⟩ := available Y ac
  exact ⟨_,l,x,y,r,c,d,rfl⟩

theorem all_reports (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (e : Span a b X Y) (w : Report a b f X Y k v)
    (z : Late (readings G a b X Y) (depth a b f k) u) : Near (2*k) v u := by
  obtain ⟨_,_,_,_,c,d,rfl⟩ := w
  exact all_readings ab h hk g e c d (admits ab h hk _ _) z

theorem report_agree (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (e : Span a b X Y) (w : Report a b f X Y k v) (z : Report a b f X Y k u) :
    Near k v u := by
  obtain ⟨r,t⟩ := RealWindow.supply (full a b f).1 e (depth a b f k)
  have l := all_reports ab h hk (full a b f) e w t
  have r' := all_reports ab h hk (full a b f) e z t
  exact ⟨fun bad => (RelationalTail.split bad r).elim l.1 r'.2,
    fun bad => (RelationalTail.split bad r).elim r'.1 l.2⟩

private theorem hit (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (e : Span a b X Y) (n : Nat) :
    ∃ v u, Report a b f X Y (2*k) v ∧ Late (readings G a b X Y) n u ∧ Near (2*k) v u := by
  have d := mulPos (positive 1) hk
  obtain ⟨v,j⟩ := exists_report h d X Y
  obtain ⟨u,t⟩ := RealWindow.supply g.1 e (n + depth a b f (2*k))
  have q := all_reports ab h d g e j (lower_cutoff (Nat.le_add_left _ _) t)
  have a := rightScale d (show (1:Int)≤2 by decide)
  rw [Int.one_mul] at a
  exact ⟨v,u,j,lower_cutoff (Nat.le_add_right _ _) t,clip d a q⟩

theorem threshold (ab : lt a b) (h : Safe a b f) (g : Samples G a b f)
    (e : Span a b X Y) (p : Value) :
    (Lower (readings G a b X Y) p ↔ Left a b f X Y p) ∧
    (Upper (readings G a b X Y) p ↔ Right a b f X Y p) := by
  constructor
  · constructor
    · rintro ⟨k,hk,n,r⟩
      obtain ⟨v,u,j,q,w⟩ := hit ab h hk g e n
      exact ⟨_,mulPos (positive 1) hk,v,j,(RelationalTail.split (r u q) v).resolve_right w.1⟩
    rintro ⟨k,hk,v,j,r⟩
    exact ⟨_,mulPos (positive 1) hk,depth a b f k,fun u q =>
      (RelationalTail.split r u).resolve_right (all_reports ab h hk g e j q).2⟩
  constructor
  · rintro ⟨k,hk,n,r⟩
    obtain ⟨v,u,j,q,w⟩ := hit ab h hk g e n
    exact ⟨_,mulPos (positive 1) hk,v,j,(RelationalTail.split (r u q) v).resolve_left w.2⟩
  rintro ⟨k,hk,v,j,r⟩
  exact ⟨_,mulPos (positive 1) hk,depth a b f k,fun u q =>
    (RelationalTail.split r u).resolve_left (all_reports ab h hk g e j q).1⟩


theorem equivalent (ab : lt a b) (h : Safe a b f) (e : Span a b X Y) (p : Value) :
    (Left a b f X Y p ↔ RationalProgram.Left a b f X Y p) ∧
    (Right a b f X Y p ↔ RationalProgram.Right a b f X Y p) := by
  obtain ⟨l,r⟩ := threshold ab h (full a b f) e p
  obtain ⟨m,n⟩ := RationalProgram.threshold ab h (full a b f) e p
  exact ⟨l.symm.trans m,r.symm.trans n⟩

#print axioms fixed_size
#print axioms budget_tight
#print axioms admits
#print axioms certified
#print axioms local_budget
#print axioms local_admits
#print axioms exists_report
#print axioms all_reports
#print axioms report_agree
#print axioms threshold
#print axioms equivalent
end RationalProgram.Fixed
