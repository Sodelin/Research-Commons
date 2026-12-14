import FamilyCoarse
set_option autoImplicit false
namespace FamilyFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

-- Two accuracy parameters: fixed k controls the width-weighted defect;
-- arbitrary j permits late real endpoint values rather than exact rational ones.
def Band (P : Value → Family) (x y v : Value) {k : Int} (hk : 0<k) :=
  ∀ j : Int, 0<j → ∃ n, ∀ p q, Late (P x) n p → Late (P y) n q →
    ∃ d, Near j (add q (neg p)) d ∧ Error hk x y d v

variable {hk : 0<k}

private theorem self (hk : 0<k) (w : Value) : Near k w w :=
  let i : ¬Sep k w w := fun h => noLt (refl _) (RelationalTail.pos hk h)
  ⟨i,i⟩

private theorem carry (e : Near k x y) (p : Same x u) (q : Same y v) : Near k u v :=
  ⟨fun r => e.1 (carrySep p.symm q.symm r),fun r => e.2 (carrySep q.symm p.symm r)⟩

private theorem plus (e : Near (2*k) x y) (f : Near (2*k) z w) :
    Near k (add x z) (add y w) := by
  have step {a b c d : Value} (s : ¬Sep (2*k) a b) (t : ¬Sep (2*k) c d) :
      ¬Sep k (add a c) (add b d) := by
    intro bad
    rcases RelationalTail.split bad (add b c) with g|g
    · exact s ((shiftSep _ _ _ _).mp g)
    rw [sym b c,sym b d] at g
    exact t ((shiftSep _ _ _ _).mp g)
  exact ⟨step e.1 f.1,step e.2 f.2⟩



theorem positive_edge (hk : 0<k) (e : Local P G a b k m) (ax : le a x)
    (xy : lt x y) (yb : le y b) (small : ¬Sep m x y)
    (edge : t=x ∨ t=y) (g : G t v) : Band P x y (area x y v) hk := by
  obtain ⟨n,h⟩ := e x y t v ax xy yb small edge g
  intro j hj
  exact ⟨n,fun p q hp hq => ⟨_,self hj _,weight (weak xy)
    ((RawRatio.rising_iff xy).mp rfl) (h p q hp hq)⟩⟩

-- Direct width-scaled error would demand eventual equality of two rational
-- approximations here. Permit arbitrary shrinking slack, not exact equality.
theorem zero_edge (hk : 0<k) (xy : Same x y) (h : Agree (P x) (P y)) (v : Value) :
    Band P x y (area x y v) hk := by
  have l : le x y := by unfold le;rw [xy];exact refl _
  intro j hj
  obtain ⟨n,f⟩ := NamedContinuity.close_of_agree h hj
  refine ⟨n,?_⟩
  intro p q hp hq
  have i := f _ _ hp hq
  have w : Near j (add q (neg p)) (add p (neg p)) :=
    ⟨fun r => i.2 ((shiftSep _ _ _ _).mp r),fun r => i.1 ((shiftSep _ _ _ _).mp r)⟩
  have z : Same (add p (neg p)) (area x y v) := by
    dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,area,delta]
    rw [xy,Int.sub_eq_add_neg,inverse,zeroTimes,zeroTimes,timesComm (-p.v),timesNeg,
      timesComm p.d p.v,inverse,zeroTimes]
  exact ⟨_,carry w rfl z,weight l rfl (self hk _)⟩

theorem compose (s : Supply (P t)) (l : Band P x t u hk) (r : Band P t y v hk) :
    Band P x y (add u v) hk := by
  intro j hj
  have i : 0<2*j := mulPos (positive 1) hj
  obtain ⟨n,f⟩ := l _ i
  obtain ⟨m,g⟩ := r _ i
  obtain ⟨w,h⟩ := s (n+m)
  refine ⟨n+m,?_⟩
  intro p q hp hq
  obtain ⟨a,t,u⟩ := f p w (lower_cutoff (Nat.le_add_right _ _) hp) (lower_cutoff (Nat.le_add_right _ _) h)
  obtain ⟨b,r,v⟩ := g w q (lower_cutoff (Nat.le_add_left _ _) h) (lower_cutoff (Nat.le_add_left _ _) hq)
  exact ⟨add a b,carry (plus t r) (CrossingChord.undo rfl p q) rfl,merge u v⟩

theorem endpoint (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (h : Secants P G a b) (hk : 0<k) (e : Local P G a b k m)
    (ax : le a x) (xy : le x y) (yb : le y b) (small : ¬Sep m x y)
    (edge : t=x ∨ t=y) (tag : G t v) : Band P x y (area x y v) hk := by
  by_cases l : x.v*y.d < y.v*x.d
  · exact positive_edge hk e ax l yb small edge tag
  obtain ⟨_,p,q⟩ := h 1 (positive 0)
  have z := anti xy (order l)
  exact zero_edge hk z (agree ab s g p q ax z yb) v

theorem cell (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (h : Secants P G a b) (hk : 0<k) (hm : 0<m) (e : Local P G a b k m)
    (ax : le a x) (yb : le y b) (xt : le x t) (ty : le t y) (small : ¬Sep m x y)
    (tag : G t v) : Band P x y (area x y v) hk := by
  have l := endpoint ab s g h hk e ax xt (trans ty yb) (fun z => small (CutMesh.right hm ty z)) (.inr rfl) tag
  have r := endpoint ab s g h hk e (trans ax xt) ty yb (fun z => small (CutMesh.left hm xt z)) (.inl rfl) tag
  have o := compose (s _ (trans ax xt) (trans ty yb)) l r
  have z := GaugeLedger.telescope x t y v
  intro j hj
  obtain ⟨n,f⟩ := o j hj
  refine ⟨n,?_⟩
  intro p q hp hq
  obtain ⟨d,c,u,w⟩ := f _ _ hp hq
  exact ⟨d,c,carryLe rfl (carryAdd z rfl) u,carryLe z rfl w⟩

theorem sums (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (h : Secants P G a b) (hk : 0<k) (hm : 0<m) (e : Local P G a b k m)
    (fine : m≤j) (ax : le a x) (yb : le y b) (r : Sum G j x y v) :
    Band P x y v hk := by
  induction r with
  | leaf xy t u v w =>
    exact cell ab s g h hk hm e ax yb u v
      (fun z => t (tri z (rightScale ((gap _ _).mp xy) fine))) w
  | join p q l r =>
    have tx := trans ax (weak (OrdinaryTag.positive_span p))
    have tb := trans (weak (OrdinaryTag.positive_span q)) yb
    exact compose (s _ tx tb) (l ax tb) (r tx yb)

#print axioms positive_edge
#print axioms zero_edge
#print axioms compose
#print axioms endpoint
#print axioms cell
#print axioms sums
end FamilyFTC
