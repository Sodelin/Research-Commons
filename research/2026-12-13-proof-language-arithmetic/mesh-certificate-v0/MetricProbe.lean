import MetricChart
import PrimitiveRate
import BarTransfer
set_option autoImplicit false
namespace MetricProbe
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff Supply Cauchy Sep Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open MovingWindow (Near)
open NamedGraph (constant Agree)
open MetricChart (Close Continuous)
open PrimitiveRate (formed Probe)
open ReverseLocal (atPoint)
variable {P : Value → Family} {X Y Z M : Family} {a b p q l u x y : Value}
variable {G : Value → Value → Prop} {k : Int}

-- Quotient convergence at one center, with rational arguments from
-- either side. The cutoff of each separate quotient may depend on x.
def Limit (P : Value → Family) (a b : Value) (X M Y : Family) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    (∀ x, le a x → Lower X x → Close m X (constant x) →
      Close k Y (formed (constant x) (atPoint P x) X M)) ∧
    (∀ y, le y b → Upper X y → Close m X (constant y) →
      Close k Y (formed X M (constant y) (atPoint P y)))

private theorem band (lp : Lower X p) (uq : Upper X q) :
    ∃ n, ∀ z, Late X n z → le p z ∧ le z q := by
  obtain ⟨k,d,i,u⟩ := lp
  obtain ⟨h,f,j,v⟩ := uq
  exact ⟨i+j,fun z hz => ⟨weak (RelationalTail.pos d
      (u z (lower_cutoff (Nat.le_add_right _ _) hz))),
    weak (RelationalTail.pos f (v z (lower_cutoff (Nat.le_add_left _ _) hz)))⟩⟩

theorem tight (sy : Supply Y) (cy : Cauchy Y) (hk : 0<k) :
    ∃ l u, Lower Y l ∧ Upper Y u ∧ ∀ Z, Lower Z l → Upper Z u → Close k Y Z := by
  obtain ⟨⟨v,h⟩,⟨w,g⟩⟩ := CleanCut.inhabited sy cy
  obtain ⟨l,u,i,o,r⟩ := CutMesh.narrow (MetricChart.core sy cy) h g hk
  refine ⟨l,u,i,o,?_⟩
  intro Z a' b'
  obtain ⟨n,t⟩ := band i o
  obtain ⟨m,f⟩ := band a' b'
  refine ⟨n+m,?_⟩
  intro x y hx hy
  obtain ⟨lx,xu⟩ := t _ (lower_cutoff (Nat.le_add_right _ _) hx)
  obtain ⟨ly,yu⟩ := f _ (lower_cutoff (Nat.le_add_left _ _) hy)
  exact ⟨fun e => r (CutMesh.left hk lx (CutMesh.right hk yu e)),
    fun e => r (CutMesh.left hk ly (CutMesh.right hk xu e))⟩

theorem criterion (sx : Supply X) (cx : Cauchy X) (sy : Supply Y) (cy : Cauchy Y) :
    Limit P a b X M Y ↔ Probe P a b X M (Lower X) (Upper X) (Lower Y) (Upper Y) := by
  constructor
  · intro h l u vl wu
    obtain ⟨k,hk,s⟩ := MetricChart.slack sy vl wu
    obtain ⟨m,hm,A,B⟩ := h k hk
    obtain ⟨p,q,lp,uq,t⟩ := MetricChart.chart sx cx hm
    have d := MetricChart.core sx cx
    exact ⟨p,q,lp,uq,
      fun x ax px lx => s _ (A x ax lx (t _ (weak px) (weak (CutAudit.separated d lx uq)))),
      fun y yb yq uy => s _ (B y yb uy (t _ (weak (CutAudit.separated d lp uy)) (weak yq)))⟩
  intro h k hk
  obtain ⟨l,u,vl,wu,s⟩ := tight sy cy hk
  obtain ⟨p,q,lp,uq,A,B⟩ := h l u vl wu
  obtain ⟨m,hm,f⟩ := MetricChart.inside sx lp uq
  refine ⟨m,hm,?_,?_⟩
  · intro x ax lx near
    obtain ⟨i,o⟩ := A x ax (f x near).1 lx
    exact s _ i o
  intro y yb uy near
  obtain ⟨i,o⟩ := B y yb (f y near).2 uy
  exact s _ i o

def Derivative (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ X M Y, Supply X ∧ Cauchy X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      Supply M ∧ Cauchy M ∧ Supply Y ∧ Cauchy Y ∧ Continuous G a b X Y ∧
      (∀ x, le a x → le x b → Agree (constant x) X → Agree (atPoint P x) M) ∧
      Limit P a b X M Y

theorem derivative (h : Derivative P G a b) : PrimitiveRate.Derivative P G a b := by
  intro L U d lo hi
  obtain ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,t,s,f⟩ := h L U d lo hi
  obtain ⟨i,j⟩ := CleanCut.inhabited sy cy
  refine ⟨X,M,Lower Y,Upper Y,sx,cx,e,sm,cm,MetricChart.core sy cy,i,j,?_,s,?_⟩
  · intro l u vl wu
    obtain ⟨p,q,lp,uq,w⟩ := (MetricChart.criterion sx cx sy cy).mp t _ _ vl wu
    exact ⟨p,q,(e p).1.mp lp,(e q).2.mp uq,w⟩
  intro l u vl wu
  obtain ⟨p,q,lp,uq,A,B⟩ := (criterion sx cx sy cy).mp f _ _ vl wu
  exact ⟨p,q,(e p).1.mp lp,(e q).2.mp uq,
    fun x ax px lx => A x ax px ((e x).1.mpr lx),
    fun y yb yq uy => B y yb yq ((e y).2.mpr uy)⟩

theorem ordinary (ab : lt a b) (dense : DenseGauge.Dense G a b)
    (h : Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (bar : GaugeBar.Bar a b) : GaugeOrdinary.Conclusion P G a b :=
  PrimitiveRate.ordinary ab dense (derivative h) s
    (fun x y _ _ _ => BarTransfer.transfer ab bar x y)

#print axioms tight
#print axioms criterion
#print axioms derivative
#print axioms ordinary
end MetricProbe
