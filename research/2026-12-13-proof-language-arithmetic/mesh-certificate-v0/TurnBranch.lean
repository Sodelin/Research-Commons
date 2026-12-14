import TurnNames
set_option autoImplicit false
namespace TurnBranch
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open MovingWindow (Near atom)
open CircleChart (Vertex)
open CircleCover (Observe)
open CircleChoice (Input idle event input tip first second base size)
open ChartChord (Site SameSite)
open MixedMesh (stage)
variable {x y z : Value} {T U : Point} {k : Int} {n : Nat} {c : Input}

def eastHalf (c : Input) := c.horizontal.L (atom 0)
def north (c : Input) := c.vertical.L (atom 0)
def south (c : Input) := c.vertical.U (atom 0)
def tick (n : Int) : Value := ⟨n,8,positive 7⟩

-- Only the two open sectors bordering the seam matter. No axiom about
-- the exact reading at the seam, or about other parts of the circle.
def Sector (c : Input) (T : Point) :=
  eastHalf c → (north c → T.U (tick 2)) ∧ (south c → T.L (tick 6))

def Answers (k : Int) (c : Input) (v : Value) :=
  ∃ T, Sector c T ∧ Observe k T v

theorem right (f : Nat → Option Bool) : eastHalf (input f) :=
  (CircleChoice.positive (input f).fx _).mpr ⟨0,refl _⟩

private theorem separate (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have t := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at t
  exact t

theorem side {f : Nat → Option Bool} {i : Nat} {b : Bool}
    (e : CircleChoice.scan f n=some (i,b)) :
    if b then north (input f) else south (input f) := by
  have g : 0<2*size i := mulPos (positive 1) (CircleChoice.size_pos i)
  have v {m : Nat} {y : Value} (u : n≤m) (t : y=second ((input f).v m)) :
      y=second (tip i b) := t.trans (congrArg second (CircleChoice.settled e u))
  cases b
  · have r : CutAudit.lt (second (tip i false)) (atom 0) := by
      change -(2*size i)*1<0*(1+size i*size i)
      rw [zeroTimes,timesComm _ 1,Int.one_mul]
      apply (gap _ _).mpr
      rw [Int.sub_eq_add_neg,Int.neg_neg,comm 0,Int.add_zero];exact g
    change south (input f)
    refine ⟨_,mulPos (tip i false).pos (atom 0).pos,n,?_⟩
    rintro y ⟨m,u,t⟩
    rw [v u t];exact separate r
  have r : CutAudit.lt (atom 0) (second (tip i true)) := by
    change 0*(1+size i*size i)<(2*size i)*1
    rw [zeroTimes,timesComm _ 1,Int.one_mul];exact g
  change north (input f)
  refine ⟨_,mulPos (atom 0).pos (tip i true).pos,n,?_⟩
  rintro y ⟨m,u,t⟩
  rw [v u t];exact separate r

theorem distinct (n : Nat) (a : Sector (eventName n true) T)
    (b : Sector (eventName n false) U) :
    T.U (tick 2) ∧ U.L (tick 6) :=
  ⟨(a (right _)).1 (side (CircleChoice.event_fire n true)),
    (b (right _)).2 (side (CircleChoice.event_fire n false))⟩

private theorem below (h : T.U x) (s : Sep k x y) (hk : 0<k)
    (e : Observe k T z) : CutAudit.lt z y := by
  obtain ⟨l,f,r⟩ := e.2
  by_cases g : z.v*y.d<y.v*z.d
  · exact g
  exact False.elim (r (CutMesh.right hk (order g) (CutMesh.left hk
    (weak (CutAudit.separated T.core f h)) s)))

private theorem above (h : T.L y) (s : Sep k x y) (hk : 0<k)
    (e : Observe k T z) : CutAudit.lt x z := by
  obtain ⟨u,f,r⟩ := e.1
  by_cases g : x.v*z.d<z.v*x.d
  · exact g
  exact False.elim (r (CutMesh.left hk (order g) (CutMesh.right hk
    (weak (CutAudit.separated T.core h f)) s)))

theorem incompatible (n : Nat) (a : Answers 4 (eventName n true) x)
    (b : Answers 4 (eventName n false) y) : CutAudit.lt x (tick 4) ∧ CutAudit.lt (tick 4) y := by
  obtain ⟨_,p,r⟩ := a
  obtain ⟨_,q,s⟩ := b
  have g := distinct n p q
  exact ⟨below g.1 (show Sep 4 (tick 2) (tick 4) by unfold RelationalTail.Sep;decide) (positive 3) r,
    above g.2 (show Sep 4 (tick 4) (tick 6) by unfold RelationalTail.Sep;decide) (positive 3) s⟩

theorem output_gap (n : Nat) (a : Answers 8 (eventName n true) x)
    (b : Answers 8 (eventName n false) y) : Sep 4 x y := by
  obtain ⟨_,p,r⟩ := a
  obtain ⟨_,q,s⟩ := b
  have g := distinct n p q
  have l := below g.1 (show Sep 8 (tick 2) (tick 3) by unfold RelationalTail.Sep;decide) (positive 7) r
  have u := above g.2 (show Sep 8 (tick 5) (tick 6) by unfold RelationalTail.Sep;decide) (positive 7) s
  exact CutMesh.left (positive 3) (weak l) (CutMesh.right (positive 3) (weak u)
    (show Sep 4 (tick 3) (tick 5) by unfold RelationalTail.Sep;decide))

theorem obstruction (n : Nat) (x : Value) :
    ∃ c, Prefix n c idle ∧ RealTurn.Circle (site c) ∧ ¬Answers 4 c x := by
  by_cases p : x.v*(tick 4).d<(tick 4).v*x.d
  · refine ⟨_,shared n false,actual _,?_⟩
    rintro ⟨_,b,s⟩
    have l := (b (right _)).2 (side (CircleChoice.event_fire n false))
    exact noLt (weak p) (above l (show Sep 4 (tick 4) (tick 6) by unfold RelationalTail.Sep;decide) (positive 3) s)
  refine ⟨_,shared n true,actual _,?_⟩
  rintro ⟨_,b,s⟩
  have u := (b (right _)).1 (side (CircleChoice.event_fire n true))
  exact p (below u (show Sep 4 (tick 2) (tick 4) by unfold RelationalTail.Sep;decide) (positive 3) s)

-- Even a variable stopping bound, and even a non-extensional choice of
-- rational approximants depending on the input NAME, fails at idle.
theorem discontinuous (F : Input → Value) (good : ∀ c, Answers 4 c (F c)) :
    ¬∃ n, ∀ c, Prefix n c idle → F c=F idle := by
  rintro ⟨n,h⟩
  obtain ⟨c,e,_,u⟩ := obstruction n (F idle)
  exact u ((h c e) ▸ good c)

-- Non-vacuity: these two names separately admit sector responses, even
-- though no single response works on their common prefix.
theorem possible (n : Nat) (hk : 0<k) :
    Answers k (eventName n true) (tick 1) ∧ Answers k (eventName n false) (tick 7) := by
  have fix (z : Value) : Observe k (rat z) z := by
    obtain ⟨a,b,t,v,h,f,g⟩ := ClosureTag.estimate_rat z hk
    exact ⟨⟨b,v,fun s => h (CutMesh.left hk f s)⟩,
      a,t,fun s => h (CutMesh.right hk g s)⟩
  have a : north (eventName n true) := side (CircleChoice.event_fire n true)
  have b : south (eventName n false) := side (CircleChoice.event_fire n false)
  exact ⟨⟨_,fun _ => ⟨fun _ => (show CutAudit.lt (tick 1) (tick 2) by unfold CutAudit.lt;decide),
    fun z => False.elim ((eventName n true).vertical.core.apart _ a z)⟩,fix _⟩,
    ⟨_,fun _ => ⟨fun z => False.elim ((eventName n false).vertical.core.apart _ z b),
    fun _ => (show CutAudit.lt (tick 6) (tick 7) by unfold CutAudit.lt;decide)⟩,fix _⟩⟩

#print axioms possible
#print axioms right
#print axioms side
#print axioms distinct
#print axioms incompatible
#print axioms output_gap
#print axioms obstruction
#print axioms discontinuous
end TurnBranch
