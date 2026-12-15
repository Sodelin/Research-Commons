import LedgerPanelCompletion
import LedgerGaugeRigidity
set_option autoImplicit false
namespace LedgerPanelMoving
open ModulusZone (Value)
open AdjacentSplice (Same plus)
open LedgerOverlayTrail (Board diffValue)
open LedgerPanelSparse (Row)
open LedgerPaddingEquiv (Reachable Linked)
open LedgerPaddingRebase (Checked)
open LedgerPanelCompletion (pair_iff)
open RelationalTail (Family Late Supply Cauchy Lower Upper lower_cutoff split)
open MovingWindow (Near)
open NamedGraph (Agree)
open SignedOrderCore PairArithmetic

structure Entry where
  row : Row
  shift : Value

abbrev Readout := Nat → Entry → Prop
def project (P : Readout) (v : Entry → Value) : Family :=
  fun n x => ∃ w, P n w ∧ x=v w

def left (P : Readout) := project P (fun p => p.row.left.total)
def adjusted (P : Readout) := project P (fun p => plus p.row.right.total p.shift)

def Actual (P : Readout) := ∀ i p, P i p → Reachable p.row.left p.row.right

def LateReceipt (P : Readout) :=
  ∀ k : Int, 0<k → ∃ n, ∀ i, n≤i → ∀ p, P i p →
    ∃ z, Checked p.row.left p.row.right z ∧ Near k z p.shift

private theorem recode {x y z : Value} {k : Int} (p : Same x y) :
    Near k x z ↔ Near k y z := by
  exact ⟨fun h=>⟨fun t=>h.1 (GaugeReplay.carrySep p.symm rfl t),
      fun t=>h.2 (GaugeReplay.carrySep rfl p.symm t)⟩,
    fun h=>⟨fun t=>h.1 (GaugeReplay.carrySep p rfl t),fun t=>h.2 (GaugeReplay.carrySep rfl p t)⟩⟩

private theorem near_link {k : Int} {x y z : Value}
    (u : Near (2*k) x y) (v : Near (2*k) y z) : Near k x z :=
  ⟨fun e=>(split e y).elim u.1 v.1,fun e=>(split e y).elim v.2 u.2⟩

theorem supply {P : Readout} (s : Supply (left P)) : Supply (adjusted P) := by
  intro n
  obtain ⟨x,i,ni,p,h,_⟩ := s n
  exact ⟨_,i,ni,p,h,rfl⟩

theorem bridge {P : Readout} (c : Cauchy (left P)) (e : LateReceipt P) :
    Agree (left P) (adjusted P) := by
  have main (k : Int) (kp : 0<k) :
      ∃ n, ∀ x y, Late (left P) n x → Late (adjusted P) n y → Near k x y := by
    have tk := mulPos (positive 1) kp
    obtain ⟨n,h⟩ := c _ tk
    obtain ⟨m,g⟩ := e _ tk
    refine ⟨n+m,?_⟩
    rintro x y a ⟨i,hi,p,pv,rfl⟩
    have pp : Late (left P) n p.row.left.total :=
      ⟨i,Nat.le_trans (Nat.le_add_right _ _) hi,p,pv,rfl⟩
    have al := lower_cutoff (Nat.le_add_right n m) a
    obtain ⟨z,⟨rt,_,ev⟩,zclose⟩ := g i (Nat.le_trans (Nat.le_add_left _ _) hi) p pv
    exact near_link ⟨h _ _ pp al,h _ _ al pp⟩
      (pair_iff.mp ((recode (LedgerPaddingRoute.sound ev)).mp zclose))
  constructor
  · intro k kp
    obtain ⟨n,h⟩ := main k kp
    exact ⟨n,fun _ _ x y=>(h _ _ x y).2⟩
  intro k kp
  obtain ⟨n,h⟩ := main k kp
  exact ⟨n,fun _ _ y x=>(h _ _ x y).1⟩

theorem receipts {P : Readout} (actual : Actual P) (a : Agree (left P) (adjusted P)) : LateReceipt P := by
  intro k kp
  obtain ⟨n,l⟩ := a.1 k kp
  obtain ⟨m,r⟩ := a.2 k kp
  refine ⟨n+m,?_⟩
  intro i ni p h
  have pl : Late (left P) i p.row.left.total := ⟨i,Nat.le_refl _,p,h,rfl⟩
  have pr : Late (adjusted P) i (plus p.row.right.total p.shift) := ⟨i,Nat.le_refl _,p,h,rfl⟩
  have near := pair_iff.mpr
    ⟨r _ _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) ni) pr)
      (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) ni) pl),
     l _ _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) ni) pl)
      (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) ni) pr)⟩
  obtain ⟨rt,linked⟩ := actual i p h
  exact ⟨_,⟨rt,linked,LedgerPaddingRoute.complete rt rfl⟩,near⟩

theorem complete_iff {P : Readout} (actual : Actual P) (c : Cauchy (left P)) :
    LateReceipt P ↔ Agree (left P) (adjusted P) :=
  ⟨bridge c,receipts actual⟩

theorem completed {P : Readout} (s : Supply (left P)) (c : Cauchy (left P))
    (e : LateReceipt P) (p : Value) :
    Supply (adjusted P) ∧ Cauchy (adjusted P) ∧
    (Lower (left P) p ↔ Lower (adjusted P) p) ∧
    (Upper (left P) p ↔ Upper (adjusted P) p) := by
  have w := supply s
  have a := bridge c e
  exact ⟨w,(NamedGraph.trans s ⟨a.2,a.1⟩ a).1,QuotientNamedCut.same_cuts s w a p⟩

namespace Fixture
open LedgerGaugeRigidity.Fixture (grid)
open MovingWindow (atom)
open LedgerPaddingChains (Chain)
open LedgerPaddingRoute (Route)
def board (v : Int) : Board :=
  ⟨fun _ _=>True,grid,
    { S:=2, pos:=positive 1, h:=1, tag:=grid.node, val:=fun _=>v
      inside:=fun i h=>⟨refl _,grid.ordered i h⟩
      mesh:=fun i h=>LedgerGaugeRigidity.Fixture.tags.mesh i h
      valid:=fun _ _=>True.intro }⟩
def e0 : Entry := ⟨⟨board 0,board 0⟩,atom 0⟩
def e1 : Entry := ⟨⟨board 0,board (-1)⟩,atom 1⟩
def input : Readout := fun _ p => p=e0 ∨ p=e1

private def link (a b : Int) : LedgerPaddingCocycle.Receipt (board a) (board b) :=
  ⟨board a,board b,JoinAudit.zero,JoinAudit.zero,Chain.self _,Chain.self _,⟨rfl,rfl⟩⟩

private theorem nearSame {x y : Value} {k : Int} (kp : 0<k) (h : Same x y) : Near k x y := by
  have m : Near k y y := ⟨fun e=>noLt (refl _) (RelationalTail.pos kp e),
    fun e=>noLt (refl _) (RelationalTail.pos kp e)⟩
  exact (recode h).mpr m

theorem no_marginal_shift_convergence :
    Supply (left input) ∧ Cauchy (left input) ∧ LateReceipt input ∧
    ¬Cauchy (project input Entry.shift) := by
  refine ⟨fun n => ⟨_,n,Nat.le_refl _,e0,.inl rfl,rfl⟩,?_,?_,?_⟩
  · intro k kp
    refine ⟨0,?_⟩
    rintro x y ⟨i,_,p,e,hx⟩ ⟨j,_,q,f,hy⟩ bad
    have xz : x=(board 0).total := by cases e <;> subst p <;> exact hx
    have yz : y=(board 0).total := by cases f <;> subst q <;> exact hy
    exact (nearSame kp (show Same x y from xz.symm ▸ yz.symm ▸ rfl)).2 bad
  · intro k kp
    refine ⟨0,?_⟩
    rintro i _ p (h|h)
    · subst p
      let rt := Route.one (link 0 0)
      exact ⟨_,⟨rt,.one _,LedgerPaddingRoute.complete rt rfl⟩,nearSame kp rfl⟩
    subst p
    let rt := Route.one (link 0 (-1))
    exact ⟨_,⟨rt,.one _,LedgerPaddingRoute.complete rt rfl⟩,nearSame kp rfl⟩
  intro c
  obtain ⟨n,h⟩ := c 1 (positive 0)
  exact h (atom 1) (atom 0) ⟨n,Nat.le_refl _,e1,.inr rfl,rfl⟩
    ⟨n,Nat.le_refl _,e0,.inl rfl,rfl⟩ (show (1:Int)≤1 from refl _)

#print axioms no_marginal_shift_convergence
end Fixture

#print axioms supply
#print axioms bridge
#print axioms receipts
#print axioms complete_iff
#print axioms completed
end LedgerPanelMoving
