import LedgerOverlayTrail
import LedgerGaugeRigidity
set_option autoImplicit false
namespace LedgerOverlayOperations
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (Same plus same_trans)
open ArbitraryTag (Table)
open LedgerOverlayCocycle (span_compose cross)
open LedgerOverlayTrail (Board Trail diffValue edge edge_exact signed_total)
open SignedOrderCore PairArithmetic
open JoinAudit (zero)
open OrientedCut (neg)

theorem span {A B : Board} {u : Value} (t : Trail A B u) : SameInterval A.grid B.grid := by
  induction t with
  | refl => exact ⟨rfl,rfl⟩
  | extend _ _ s ih => exact span_compose ih s

private theorem zeroPlus (x : Value) : Same (plus zero x) x := by
  change (0*x.d+x.v*1)*x.d=x.v*(1*x.d)
  rw [zeroTimes,timesComm x.v 1,Int.one_mul,comm 0,Int.add_zero,Int.one_mul]

/-- The two table totals and represented span decide whether a claimed
    aggregate can be backed by an honest signed overlap trail. -/
theorem produce_iff (A B : Board) (claim : Value) :
    (∃ r, Trail A B r ∧ Same r claim) ↔
      SameInterval A.grid B.grid ∧ Same (diffValue A.total B.total) claim := by
  constructor
  · rintro ⟨r,t,e⟩
    exact ⟨span t,same_trans (signed_total t).symm e⟩
  rintro ⟨s,e⟩
  exact ⟨_,Trail.extend (Trail.refl A) B s,
    same_trans (zeroPlus _) (same_trans (edge_exact A B s) e)⟩

private theorem negate {x y : Value} (h : Same x y) : Same (neg x) (neg y) := by
  change (-x.v)*y.d=(-y.v)*x.d
  change x.v*y.d=y.v*x.d at h
  rw [timesComm (-x.v) y.d,timesComm (-y.v) x.d,timesNeg,timesNeg,
    timesComm y.d x.v,timesComm x.d y.v,h]

private theorem flip (x y : Value) : Same (diffValue y x) (neg (diffValue x y)) := by
  change cross y x*(x.d*y.d)=(-cross x y)*(y.d*x.d)
  rw [cross,cross,diff,timesComm x.d y.d]

/-- Reverse the comparison rather than the physical grid orientation. -/
theorem reverse {A B : Board} {u : Value} (h : Trail A B u) :
    ∃ r, Trail B A r ∧ Same r (neg u) := by
  have s := span h
  exact (produce_iff B A _).mpr ⟨⟨s.1.symm,s.2.symm⟩,
    same_trans (flip A.total B.total) (negate (signed_total h).symm)⟩

private theorem assoc (x y z : Value) : Same (plus (plus x y) z) (plus x (plus y z)) := by
  dsimp only [Same,plus]
  rw [distributeLeft (x.v*y.d) (y.v*x.d) z.d,
    distributeLeft (y.v*z.d) (z.v*y.d) x.d,asc]
  apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _

/-- Literal concatenation by induction on the supplied second trail. -/
theorem append {A B C : Board} {u v : Value} (h : Trail A B u) (g : Trail B C v) :
    ∃ r, Trail A C r ∧ Same r (plus u v) := by
  induction g with
  | refl =>
    refine ⟨u,h,?_⟩
    change u.v*(u.d*1)=(u.v*1+0*u.d)*u.d
    rw [timesComm u.d 1,timesComm u.v 1,Int.one_mul,Int.one_mul,zeroTimes,Int.add_zero]
  | extend trail D s ih =>
    obtain ⟨r,p,e⟩ := ih
    exact ⟨_,Trail.extend p D s,
      same_trans (GaugeReplay.carryAdd e rfl) (assoc _ _ _)⟩

namespace Shifted
open LedgerGaugeRigidity.Fixture (grid)

def move : Native :=
  { grid with
    node := fun i=>grid.node i+1
    ordered := fun i h=>orderJoin (grid.ordered i h) (refl 1) }

private def tags (g : Native) (wide : ∀ i,i<g.last→g.node (i+1)-g.node i≤1) :
    Table (fun _ _=>True) g :=
  { S:=1, pos:=positive 0, h:=1, tag:=g.node, val:=fun _=>0
    inside:=fun i h=>⟨refl _,g.ordered i h⟩, mesh:=wide, valid:=fun _ _=>True.intro }

def original : Board :=
  ⟨fun _ _=>True,grid,tags grid (fun i h=> LedgerGaugeRigidity.Fixture.tags.mesh i h)⟩

def displaced : Board :=
  ⟨fun _ _=>True,move,tags move (fun i h=>by
    change (grid.node (i+1)+1)-(grid.node i+1)≤1
    rw [←subJoin,diag,Int.add_zero]
    exact LedgerGaugeRigidity.Fixture.tags.mesh i h)⟩

theorem width_and_total_insufficient :
    Same original.total displaced.total ∧
    original.grid.node original.grid.last-original.grid.node 0=
      displaced.grid.node displaced.grid.last-displaced.grid.node 0 ∧
    ¬∃ u, Trail original displaced u := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨u,t⟩
  exact (show (0:Int)≠1 from by decide) (span t).1

#print axioms width_and_total_insufficient
end Shifted

#print axioms span
#print axioms produce_iff
#print axioms reverse
#print axioms append
end LedgerOverlayOperations
