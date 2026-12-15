import MixedDirectedIntegrals1810
import ChartRepairChain1740
set_option autoImplicit false
namespace SignedIntegralPaths
open ChartRepairChain (Carrier ready)
open CutHost (Point less)
open ClosureTag (Inside)
open CutAudit (lt)
open ModulusZone (Value)
open RationalDensity (Graph)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open MovingWindow (atom)
open OrientedCut (neg involution)
open SignedOrderCore
open SignedChartComposition (Up Down)
abbrev Budget := FlexibleMeshBudget.Cofinal
abbrev Repair := ReverseCellSupport.Repair
abbrev Reflect := ReflectedIntegral.graph

abbrev Site (P : Carrier) := { X : Point // Inside P.left P.right X }
def Between (P : Carrier) (x y : Site P) := intrinsic P.graph x.2 y.2

inductive Edge : Carrier → Carrier → Type where
  | up {a b : Value} {A B : Graph} (f : Value→Value)
      (chart : Up f a b) (span : lt a b)
      (forward : Budget f A B a b) (back : Repair f A B a b) :
      Edge ⟨A,a,b⟩ ⟨B,f a,f b⟩
  | down {a b : Value} {A B : Graph} (f : Value→Value)
      (chart : Down f a b) (span : lt a b)
      (forward : Budget (fun t=>neg (f t)) A (Reflect B) a b)
      (back : Repair (fun t=>neg (f t)) A (Reflect B) a b) :
      Edge ⟨A,a,b⟩ ⟨B,f b,f a⟩

def Edge.pull {P Q : Carrier} (E : Edge P Q) : Site Q → Site P :=
  match E with
  | .up _ C _ _ _ => fun x=>⟨_,CofinalChart.inverse_inside C x.2⟩
  | .down _ C _ _ _ => fun x=>⟨_,DecreasingCofinalChart.inverse_inside C x.2⟩

def Edge.flips {P Q : Carrier} : Edge P Q → Bool
  | .up .. => false
  | .down .. => true

theorem edge_ready {P Q : Carrier} (E : Edge P Q) (T : ready Q) : ready P := by
  cases E with
  | up f C A B R =>
    exact (ReverseCellSupport.repair_exact (CofinalChartIntegral.geometry C) A B R T).1
  | down f C A B R =>
    exact FlexibleDecreasingIntegral.source_integrates C A B
      (MixedDirectedIntegrals.reflected_repair_supply C A B R T) T

theorem edge_exact {P Q : Carrier} (E : Edge P Q) (T : ready Q) (x y : Site Q) :
    Agree (Between P (E.pull x) (E.pull y)) (Between Q x y) := by
  cases E with
  | up f C A B R =>
    have G := (ReverseCellSupport.repair_exact (CofinalChartIntegral.geometry C) A B R T).1
    exact FlexibleChartIntegral.rooted_order_free C A B G.1 T x.2 y.2
  | down f C A B R =>
    exact FlexibleDecreasingIntegral.rooted C A B
      (MixedDirectedIntegrals.reflected_repair_supply C A B R T) T x.2 y.2

theorem edge_order {P Q : Carrier} (E : Edge P Q) (x y : Site Q) :
    less (E.pull x).1 (E.pull y).1 ↔
      if E.flips then less y.1 x.1 else less x.1 y.1 := by
  cases E with
  | up f C A B R =>
    exact CofinalChartOrder.inverse_order C x.2 y.2
  | down f C A B R =>
    exact DecreasingCofinalChart.inverse_order C y.2 x.2

inductive Path : Carrier → Carrier → Type where
  | empty (P : Carrier) : Path P P
  | cons {P Q R : Carrier} (edge : Edge P Q) (tail : Path Q R) : Path P R

def Path.pull {P Q : Carrier} (H : Path P Q) : Site Q → Site P :=
  match H with
  | .empty _ => fun x=>x
  | .cons E H => fun x=>E.pull (H.pull x)

def Path.flips {P Q : Carrier} : Path P Q → Bool
  | .empty _ => false
  | .cons E H => if E.flips then !H.flips else H.flips

theorem path_ready {P Q : Carrier} (H : Path P Q) (T : ready Q) : ready P := by
  induction H with
  | empty P => exact T
  | cons E H I => exact edge_ready E (I T)

private theorem site_ready {P : Carrier} (G : ready P) (x y : Site P) :
    RelationalTail.Supply (Between P x y) ∧ RelationalTail.Cauchy (Between P x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left P.left)
    (OneSidedTagObstruction.flat_integrates (anchor_left P.left) (atom 0)) G x.2 y.2

/-- Every edge's real integral is derived backward from the final
    integrable graph and its actual local repair. No intermediate integral
    or chosen mesh family needs to be supplied. -/
theorem path_exact {P Q : Carrier} (H : Path P Q) (T : ready Q) (x y : Site Q) :
    Agree (Between P (H.pull x) (H.pull y)) (Between Q x y) := by
  induction H with
  | empty P =>
    have Q := (site_ready T x y).2
    exact ⟨Q,Q⟩
  | cons E H I =>
    have G := path_ready H T
    exact NamedGraph.trans (site_ready G (H.pull x) (H.pull y)).1
      (edge_exact E G (H.pull x) (H.pull y)) (I T x y)

/-- Orientation is the parity of the chart declarations, not a test on
    the particular represented endpoints. -/
theorem path_order {P Q : Carrier} (H : Path P Q) (x y : Site Q) :
    less (H.pull x).1 (H.pull y).1 ↔
      if H.flips then less y.1 x.1 else less x.1 y.1 := by
  induction H with
  | empty P => exact Iff.rfl
  | cons E H I =>
    change less (E.pull (H.pull x)).1 (E.pull (H.pull y)).1 ↔
      if (if E.flips then !H.flips else H.flips) then less y.1 x.1 else less x.1 y.1
    refine (edge_order E (H.pull x) (H.pull y)).trans ?_
    cases r : E.flips <;> cases s : H.flips
    · have K := I x y
      rw [s] at K
      exact K
    · have K := I x y
      rw [s] at K
      exact K
    · have K := I y x
      rw [s] at K
      exact K
    · have K := I y x
      rw [s] at K
      exact K

def Path.append {P Q R : Carrier} : Path P Q → Path Q R → Path P R
  | .empty _, H => H
  | .cons E H, J => .cons E (H.append J)

theorem pull_append {P Q R : Carrier} (H : Path P Q) (J : Path Q R) (x : Site R) :
    (H.append J).pull x=H.pull (J.pull x) := by
  induction H with
  | empty P => rfl
  | cons E H I => exact congrArg E.pull (I J)

theorem path_alias {P Q : Carrier} (H : Path P Q) (x y : Site Q) (A : CutHost.Same x.1 y.1) :
    CutHost.Same (H.pull x).1 (H.pull y).1 := by
  have p : ¬less x.1 y.1 := by
    rintro ⟨q,L,R⟩
    exact y.1.core.apart q R ((A q).2.mp L)
  have q : ¬less y.1 x.1 := by
    rintro ⟨z,L,R⟩
    exact x.1.core.apart z R ((A z).2.mpr L)
  apply CutHost.tight
  · intro N
    have J := (path_order H x y).mp N
    cases e : H.flips
    · rw [e] at J
      exact p J
    · rw [e] at J
      exact q J
  · intro N
    have J := (path_order H y x).mp N
    cases e : H.flips
    · rw [e] at J
      exact q J
    · rw [e] at J
      exact p J

theorem append_flips {P Q R : Carrier} (H : Path P Q) (J : Path Q R) :
    (H.append J).flips=(if H.flips then !J.flips else J.flips) := by
  induction H with
  | empty P => rfl
  | cons E H I =>
    change (if E.flips then !(H.append J).flips else (H.append J).flips) =
      (if (if E.flips then !H.flips else H.flips) then !J.flips else J.flips)
    rw [I J]
    cases E.flips <;> cases H.flips <;> cases J.flips <;> rfl

#print axioms edge_ready
#print axioms edge_exact
#print axioms edge_order
#print axioms path_ready
#print axioms path_exact
#print axioms path_order
#print axioms pull_append
#print axioms path_alias
#print axioms append_flips
end SignedIntegralPaths
