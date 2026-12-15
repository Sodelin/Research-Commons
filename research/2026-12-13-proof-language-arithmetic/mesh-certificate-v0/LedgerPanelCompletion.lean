import LedgerPanelSparse
set_option autoImplicit false
namespace LedgerPanelCompletion
open ModulusZone (Value)
open AdjacentSplice (Same plus)
open LedgerOverlayTrail (Board diffValue)
open LedgerOverlayCocycle (cross)
open LedgerPanelSparse (Row)
open LedgerPaddingEquiv (Reachable)
open LedgerPaddingRebase (Checked)
open LedgerPaddingRoute (sound complete)
open RelationalTail (Family Late Supply Cauchy Sep Lower Upper lower_cutoff split)
open MovingWindow (Near)
open NamedGraph (Agree)
open SignedOrderCore PairArithmetic

abbrev Readout := Nat → Row → Prop
def view (P : Readout) (f : Row → Value) : Family :=
  fun n x => ∃ p, P n p ∧ x=f p

def seenLeft (P : Readout) := view P (fun p => p.left.total)
def seenRight (P : Readout) (d : Value) := view P (fun p => plus p.right.total d)

def Actual (P : Readout) := ∀ n p, P n p → Reachable p.left p.right

def LateReceipt (P : Readout) (d : Value) :=
  ∀ k : Int, 0<k → ∃ n, ∀ i, n≤i → ∀ p, P i p →
    ∃ z, Checked p.left p.right z ∧ Near k z d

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

private theorem cancel (x y : Value) : Same (plus (diffValue x y) y) x := by
  change ((x.v*y.d-y.v*x.d)*y.d+y.v*(x.d*y.d))*x.d=x.v*((x.d*y.d)*y.d)
  rw [subTimes,slide y.v x.d y.d,Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero]
  apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _

private theorem swap (x y : Value) : Same (plus x y) (plus y x) := by
  change (x.v*y.d+y.v*x.d)*(y.d*x.d)=(y.v*x.d+x.v*y.d)*(x.d*y.d)
  rw [comm (x.v*y.d),timesComm y.d x.d]

private theorem near_recode {x y a b : Value} {k : Int} (p : Same x a) (q : Same y b) :
    Near k x y ↔ Near k a b := by
  exact ⟨fun h=>⟨fun t=>h.1 (GaugeReplay.carrySep p.symm q.symm t),
    fun t=>h.2 (GaugeReplay.carrySep q.symm p.symm t)⟩,
    fun h=>⟨fun t=>h.1 (GaugeReplay.carrySep p q t),fun t=>h.2 (GaugeReplay.carrySep q p t)⟩⟩

private theorem near_link {k : Int} {x y z : Value}
    (u : Near (2*k) x y) (v : Near (2*k) y z) : Near k x z :=
  ⟨fun e=>(split e y).elim u.1 v.1,fun e=>(split e y).elim v.2 u.2⟩

theorem pair_iff {x y d : Value} {k : Int} :
    Near k (diffValue x y) d ↔ Near k x (plus y d) := by
  have z : Near k (diffValue x y) d ↔ Near k (plus (diffValue x y) y) (plus d y) :=
    ⟨fun h => ⟨fun p=>h.1 ((shiftSep _ _ _ _).mp p),fun p=>h.2 ((shiftSep _ _ _ _).mp p)⟩,
     fun h => ⟨fun p=>h.1 ((shiftSep _ _ _ _).mpr p),fun p=>h.2 ((shiftSep _ _ _ _).mpr p)⟩⟩
  exact z.trans (near_recode (cancel x y) (swap d y))

theorem supply {P : Readout} {d : Value} (s : Supply (seenLeft P)) : Supply (seenRight P d) := by
  intro n
  obtain ⟨x,i,ni,p,h,_⟩ := s n
  exact ⟨_,i,ni,p,h,rfl⟩

theorem bridge {P : Readout} {d : Value} (c : Cauchy (seenLeft P)) (e : LateReceipt P d) :
    Agree (seenLeft P) (seenRight P d) := by
  have main (k : Int) (kp : 0<k) :
      ∃ n, ∀ x y, Late (seenLeft P) n x → Late (seenRight P d) n y → Near k x y := by
    have tk := mulPos (positive 1) kp
    obtain ⟨n,h⟩ := c _ tk
    obtain ⟨m,g⟩ := e _ tk
    refine ⟨n+m,?_⟩
    rintro x y a ⟨i,hi,p,pv,rfl⟩
    have pp : Late (seenLeft P) n p.left.total :=
      ⟨i,Nat.le_trans (Nat.le_add_right _ _) hi,p,pv,rfl⟩
    have al := lower_cutoff (Nat.le_add_right n m) a
    obtain ⟨z,⟨rt,_,ev⟩,zclose⟩ := g i (Nat.le_trans (Nat.le_add_left _ _) hi) p pv
    have zz := (near_recode (sound ev) rfl).mp zclose
    exact near_link ⟨h _ _ pp al,h _ _ al pp⟩ (pair_iff.mp zz)
  constructor
  · intro k kp
    obtain ⟨n,h⟩ := main k kp
    exact ⟨n,fun _ _ x y=>(h _ _ x y).2⟩
  intro k kp
  obtain ⟨n,h⟩ := main k kp
  exact ⟨n,fun _ _ y x=>(h _ _ x y).1⟩

theorem receipts {P : Readout} {d : Value} (actual : Actual P)
    (a : Agree (seenLeft P) (seenRight P d)) : LateReceipt P d := by
  intro k kp
  obtain ⟨n,l⟩ := a.1 k kp
  obtain ⟨m,r⟩ := a.2 k kp
  refine ⟨n+m,?_⟩
  intro i ni p h
  have pl : Late (seenLeft P) i p.left.total := ⟨i,Nat.le_refl _,p,h,rfl⟩
  have pr : Late (seenRight P d) i (plus p.right.total d) := ⟨i,Nat.le_refl _,p,h,rfl⟩
  have near := pair_iff.mpr
    ⟨r _ _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) ni) pr)
      (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) ni) pl),
     l _ _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) ni) pl)
      (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) ni) pr)⟩
  obtain ⟨rt,linked⟩ := actual i p h
  exact ⟨_,⟨rt,linked,complete rt rfl⟩,near⟩

theorem complete_iff {P : Readout} {d : Value} (actual : Actual P) (c : Cauchy (seenLeft P)) :
    LateReceipt P d ↔ Agree (seenLeft P) (seenRight P d) :=
  ⟨bridge c,receipts actual⟩

theorem completed {P : Readout} {d : Value} (s : Supply (seenLeft P)) (c : Cauchy (seenLeft P))
    (e : LateReceipt P d) (p : Value) :
    Supply (seenRight P d) ∧ Cauchy (seenRight P d) ∧
    (Lower (seenLeft P) p ↔ Lower (seenRight P d) p) ∧
    (Upper (seenLeft P) p ↔ Upper (seenRight P d) p) := by
  have w := supply (d:=d) s
  have a := bridge c e
  exact ⟨w,(NamedGraph.trans s ⟨a.2,a.1⟩ a).1,QuotientNamedCut.same_cuts s w a p⟩

#print axioms pair_iff
#print axioms supply
#print axioms bridge
#print axioms receipts
#print axioms complete_iff
#print axioms completed
end LedgerPanelCompletion
