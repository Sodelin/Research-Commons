import HybridGaugeRoster
set_option autoImplicit false
namespace GaugeZoneForest
open ModulusZone (Value)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open RationalDensity (Graph Dense)
open GaugeConnectivity (Ball)
open GaugeBalls (Finite)
open CompactLocalGauge (HasTag)
open LocalGaugeCancellation (Local)
open HybridGaugeRoster (Slice)
variable {a b l u v w : Value} {R : Value → Nat → Prop} {n : Nat}

theorem restrict_slice (h : Slice a b l u R n) (p : le l v) (q : le w u) :
    Slice a b v w R n := by
  obtain ⟨N,T,M,c⟩ := h
  exact ⟨N,T,M,fun x vx xw=>c x (transV p vx) (transV xw q)⟩

/-- Finite zones are separate geometric/analytic inputs. A bridge chart
    need not have its center in its own zone, only in the overall window.
    Overlaps need not carry any matching choice of tags or ranks. -/
inductive Zones (a b : Value) (R : Value → Nat → Prop) (n : Nat) : Value → Value → Prop
  | dense₀ {l u : Value} (m : Nat) : le a l → le l u → le u b →
      Dense (fun t _=>R t m) l u → Zones a b R n l u
  | compact {l u : Value} : le a l → le u b → Finite l u R n → Zones a b R n l u
  | bridge {l u : Value} (t : Value) (m : Nat) : le a t → le t b →
      R t m → Ball n m t l → Ball n m t u → Zones a b R n l u
  | overlap {l u v w : Value} : Zones a b R n l u → Zones a b R n v w →
      le v u → le u w → Zones a b R n l w

theorem to_slice (p : Zones a b R n l u) : Slice a b l u R n := by
  induction p with
  | dense₀ m al lu ub d =>
    obtain ⟨N,T,M,f⟩ := CompactLocalGauge.dense_rank_cover (n:=n) (m:=m) lu d
    refine HybridGaugeRoster.lift al ub ⟨N,T,M,?_⟩
    intro z lz zu
    obtain ⟨i,hi,l,u,p,h⟩ := f z lz zu
    exact ⟨i,hi,l,u,p.1.symm ▸ p.2,h⟩
  | compact al ub f => exact HybridGaugeRoster.lift al ub f
  | bridge t m at' tb f g h => exact HybridGaugeRoster.bridge t m at' tb f g h
  | overlap _ _ vu uw l r =>
    exact HybridGaugeRoster.append l (restrict_slice r vu (refl _))

theorem finite (p : Zones a b R n a b) : Finite a b R n := to_slice p

def LocalZones (G : Graph) (P : Value → Value) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∀ x y, le a x → lt x y → le y b →
    Zones x y (HasTag G (Local P a b j)) n x y

theorem checked {G : Graph} {P : Value → Value} (p : LocalZones G P a b) :
    LatticeGaugeCheck.CheckedRosters G P a b := by
  intro j hj n x y ax xy yb
  exact HybridGaugeRoster.roster (weak xy) (finite (p j hj n x y ax xy yb))

theorem from_hybrid {G : Graph} {P : Value → Value} (h : HybridGaugeRoster.Hybrid G P a b) :
    LocalZones G P a b := by
  intro j hj n x y ax xy yb
  obtain ⟨l,u,xl,lu,uy,⟨ml,d⟩,⟨mr,f⟩,t,m,xt,ty,z,s,r⟩ := h j hj n x y ax xy yb
  exact .overlap
    (.overlap (.dense₀ ml (refl _) xl (transV lu uy) d) (.bridge t m xt ty z s r)
      (refl _) lu)
    (.dense₀ mr (transV xl lu) uy (refl _) f) (refl _) uy

#print axioms from_hybrid

theorem exact {G : Graph} {P : Value → Value} (g : OrdinaryFreeSeam.Integrates G a b)
    (p : LocalZones G P a b) :
    RationalCancellationTransfer.RationalExact G a b (CompletedPacket.increment P) :=
  LatticeGaugeCheck.exact g (checked p)

open MovingWindow (atom)

def quarter : Value := ⟨1,4,positive 3⟩
def mid : Value := ⟨1,2,positive 1⟩
def threeQuarters : Value := ⟨3,4,positive 3⟩
def twoCenters (t : Value) (m : Nat) := (t=quarter ∨ t=threeQuarters) ∧ m=1

/-- Two overlapping local charts suffice for this genuinely sparse roster. -/
theorem sparse_cover : Finite (atom 0) (atom 1) twoCenters 1 := by
  apply finite
  have l : Zones (atom 0) (atom 1) twoCenters 1 (atom 0) mid := by
    refine .bridge quarter 1 ?_ ?_ ⟨.inl rfl,rfl⟩ ?_ ?_
    · change (0:Int)≤1;decide
    · change (1:Int)≤4;decide
    · unfold Ball GaugeFront.closeAt RelationalTail.Sep quarter atom;decide
    · unfold Ball GaugeFront.closeAt RelationalTail.Sep quarter mid;decide
  have r : Zones (atom 0) (atom 1) twoCenters 1 mid (atom 1) := by
    refine .bridge threeQuarters 1 ?_ ?_ ⟨.inr rfl,rfl⟩ ?_ ?_
    · change (0:Int)≤3;decide
    · change (3:Int)≤4;decide
    · unfold Ball GaugeFront.closeAt RelationalTail.Sep mid threeQuarters;decide
    · unfold Ball GaugeFront.closeAt RelationalTail.Sep threeQuarters atom;decide
  exact .overlap l r (refl _) (show le mid (atom 1) by change (1:Int)≤2;decide)

theorem no_left_dense {b : Value} (ab : le (atom 0) b) (m : Nat) :
    ¬Dense (fun t _=>twoCenters t m) (atom 0) b := by
  intro h
  obtain ⟨x,v,_,_,_,xq,r,_⟩ := h (atom 0) (atom (-1)) quarter (refl _) ab
    (show lt (atom (-1)) (atom 0) by change (-1:Int)<0;decide)
    (show lt (atom 0) quarter by change (0:Int)<1;decide)
  cases r with
  | inl s => subst x;exact noLt (refl _) xq
  | inr s => subst x;exact noLt (show le quarter threeQuarters by change (4:Int)≤12;decide) xq

theorem no_single_bridge :
    ¬∃ t m, twoCenters t m ∧ Ball 1 m t (atom 0) ∧ Ball 1 m t (atom 1) := by
  rintro ⟨t,m,⟨f,g⟩,l,r⟩
  subst m
  cases f with
  | inl h =>
    subst t
    have e := r.2.1
    change ¬(4:Int)≤2*(4-1) at e
    exact e (by decide)
  | inr h =>
    subst t
    have e := l.1.1
    change ¬(4:Int)≤2*(3-0) at e
    exact e (by decide)

#print axioms sparse_cover
#print axioms no_left_dense
#print axioms no_single_bridge

#print axioms restrict_slice
#print axioms to_slice
#print axioms finite
#print axioms checked
#print axioms exact
end GaugeZoneForest
