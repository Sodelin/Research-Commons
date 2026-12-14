import WeightedGauge
set_option autoImplicit false
namespace GaugeReplay
open ModulusZone (Value)
open RelationalTail (Family Supply Lower Upper Late lower_cutoff Sep Below)
open SignedOrderCore PairArithmetic
open NamedGraph (constant)
open WindowSlope (area le)
open EndpointMotion (add)
open ReverseLocal (atPoint)
open GaugeLedger (Between)
open GaugeWindow (increment)
open WeightedGauge (Weighted sums)
open CutAudit (lt)
variable {a b x y l u z : Value} {j k : Int} {F G : Family}
variable {P : Value → Family} {D : (Value → Prop) → (Value → Prop) → Family → Prop}
variable {n : Nat}

-- No mesh, level, index, function, Cauchy name or selector on the wire.
inductive Tree where
  | cell (low high report : Value)
  | fork (seam : Value) (left right : Tree)

structure Result where
  low : Value
  high : Value
  score : Value

def run : Tree → Value → Value → Result
  | .cell p q r, x, y => ⟨area x y p,area x y q,area x y r⟩
  | .fork m s t, x, y =>
    let L := run s x m
    let R := run t m y
    ⟨add L.low R.low,add L.high R.high,add L.score R.score⟩

def check (k : Int) (r : Result) : Bool :=
  decide (0<k ∧ r.low.v*r.score.d ≤ r.score.v*r.low.d ∧
    r.score.v*r.high.d ≤ r.high.v*r.score.d ∧
    ¬(r.low.d*r.high.d ≤ k*(r.high.v*r.low.d-r.low.v*r.high.d)))

private theorem reflect (Q : Prop) [d : Decidable Q] : decide Q = true ↔ Q := by
  cases d with
  | isTrue h => exact ⟨fun _ => h,fun _ => rfl⟩
  | isFalse h => exact ⟨(fun e => nomatch e),fun e => False.elim (h e)⟩

theorem check_iff (r : Result) : check k r = true ↔
    0<k ∧ le r.low r.score ∧ le r.score r.high ∧ ¬Sep k r.low r.high :=
  reflect _

-- This proof is not decided by the finite arithmetic. It is all the
-- analytic information used to justify the enclosure, after erasure.
def Valid (P : Value → Family) : Tree → Value → Value → Prop
  | .cell p q _, x, y =>
      Between (atPoint P x) (atPoint P y) (area x y p) (area x y q)
  | .fork m s t, x, y => Supply (atPoint P m) ∧ Valid P s x m ∧ Valid P t m y

theorem enclosure {r : Tree} (h : Valid P r x y) :
    Between (atPoint P x) (atPoint P y) (run r x y).low (run r x y).high := by
  induction r generalizing x y with
  | cell p q v => exact h
  | fork m t u f g =>
    obtain ⟨s,c,d⟩ := h
    exact GaugeLedger.glue s (f c) (g d)

private theorem bounds (d : Weighted P D a b j k x y l u F) : le a x ∧ le y b := by
  induction d with
  | leaf ax _ yb => exact ⟨ax,yb⟩
  | join _ _ left right => exact ⟨left.1,right.2⟩

/-- Erase a genuine tagged evaluation to finite integers. Both the
    summed bands and the exact rational score are preserved, even if
    some leaf report is outside its local band. -/
theorem erase (d : Weighted P D a b j k x y l u F)
    (s : EndpointTest.Supplied P a b) (h : Late F n z) :
    ∃ r, Valid P r x y ∧ run r x y = ⟨l,u,z⟩ := by
  induction d generalizing n z with
  | @leaf x y L U p q l u Y ax _ yb _ _ _ _ t px yq nx ny _ _ _ _ _ =>
    obtain ⟨_,_,v,_,rfl⟩ := h
    obtain ⟨elo,ehi⟩ := t.2.2.2.2 x y ax yb px yq nx ny
    exact ⟨.cell l u v,GaugeLedger.leafBound elo ehi,rfl⟩
  | @join x y z' l u i o A B d e left right =>
    obtain ⟨_,_,v,w,hv,hw,rfl⟩ := h
    obtain ⟨r,g,er⟩ := left hv
    obtain ⟨t,f,et⟩ := right hw
    have ay := (bounds e).1
    have yb := (bounds d).2
    refine ⟨.fork y r t,⟨s _ ay yb,g,f⟩,?_⟩
    unfold run
    rw [er,et]

theorem compile (s : EndpointTest.Supplied P a b) (u : sums P D a b n z) :
    ∃ r, Valid P r a b ∧ check (Int.ofNat n+1) (run r a b) = true ∧ (run r a b).score=z := by
  obtain ⟨_,_,_,_,_,_,_,d,m,f,l,h⟩ := u
  obtain ⟨r,v,e⟩ := erase d s f
  refine ⟨r,v,?_⟩
  rw [e]
  exact ⟨(check_iff _).mpr ⟨positive n,l,h,m⟩,rfl⟩

#print axioms check_iff
#print axioms enclosure
#print axioms erase
#print axioms compile

/-- Optional strict threshold requests, encoded by rational pairs. -/
def accept (k : Int) (p q : Value) (r : Result) : Bool :=
  decide (check k r = true ∧ p.v*r.low.d < r.low.v*p.d ∧ r.high.v*q.d < q.v*r.high.d)

theorem accept_iff (p q : Value) (r : Result) : accept k p q r = true ↔
    check k r = true ∧ lt p r.low ∧ lt r.high q := reflect _

private theorem sep_of_lt (h : lt x y) : Sep (x.d*y.d) x y := by
  have e := scale (mulPos x.pos y.pos)
    (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at e
  exact e

private theorem push {p : Value} (h : Below (constant x) F) (e : lt p x) : Lower F p := by
  have w := mulPos (positive 1) (mulPos p.pos x.pos)
  obtain ⟨i,f⟩ := h _ w
  exact ⟨_,w,i,fun z hz => (RelationalTail.split (sep_of_lt e) z).resolve_right
    (f x z ⟨i,Nat.le_refl _,rfl⟩ hz)⟩

private theorem pull {q : Value} (h : Below F (constant x)) (e : lt x q) : Upper F q := by
  have w := mulPos (positive 1) (mulPos x.pos q.pos)
  obtain ⟨i,f⟩ := h _ w
  exact ⟨_,w,i,fun z hz => (RelationalTail.split (sep_of_lt e) z).resolve_left
    (f z x hz ⟨i,Nat.le_refl _,rfl⟩)⟩

/-- Two separate trust layers: finite rational tests and local validity.
    The checker does not verify arbitrary completed graphs. -/
theorem sound {r : Tree} {p q : Value} (h : Valid P r a b)
    (test : accept k p q (run r a b) = true) :
    Lower (increment P a b) p ∧ Upper (increment P a b) q ∧
      lt p (run r a b).score ∧ lt (run r a b).score q ∧
      ¬Sep k (run r a b).low (run r a b).high := by
  obtain ⟨t,lo,hi⟩ := (accept_iff _ _ _).mp test
  obtain ⟨_,l,u,n⟩ := (check_iff _).mp t
  obtain ⟨f,g⟩ := GaugeLedger.endpoint (enclosure h)
  exact ⟨push f lo,pull g hi,
    RelationalTail.pos (mulPos p.pos (run r a b).low.pos)
      (CutMesh.right (mulPos p.pos (run r a b).low.pos) l (sep_of_lt lo)),
    RelationalTail.pos (mulPos (run r a b).high.pos q.pos)
      (CutMesh.left (mulPos (run r a b).high.pos q.pos) u (sep_of_lt hi)),n⟩

#print axioms accept_iff
#print axioms sound

section
open MovingWindow (atom)
private def half : Value := ⟨1,2,positive 1⟩
private def demo := run (.fork half (.cell (atom 1) (atom 1) (atom 1))
    (.cell (atom 3) (atom 3) (atom 3))) (atom 0) (atom 1)
-- Arithmetic checks only: exact reading two, interior and boundary.
#eval (accept 100 (atom 1) (atom 3) demo, accept 100 (atom 2) (atom 3) demo,
  check 0 demo, check 1 (run (.cell (atom 0) (atom 1) (atom 0)) (atom 0) (atom 1)))
end
end GaugeReplay
