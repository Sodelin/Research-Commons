import RealLinear
import PellGauge
set_option autoImplicit false
namespace PellLinear
open PellAudit (Pell defect)
open PellGauge (inside)
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Sep Late)
open SignedOrderCore PairArithmetic
open MovingWindow (atom Near)
open NamedGraph (constant Agree)
variable {n : Nat} {x q : Value}

theorem bounded (p : Pell n x) : inside x := by
  refine ⟨p.2.1,?_⟩
  apply order
  intro z
  have a := ltScale (tri x.pos p.2.1) z
  rw [switch x.v] at a
  have f := p.2.2.2
  unfold defect at f
  have g := ltScale x.pos z
  rw [switch x.d,timesComm x.d x.v] at g
  have := mulPos x.pos x.pos
  omega

private theorem enclosed (e : Agree Pell (constant q)) : inside q := by
  obtain ⟨n,h⟩ := NamedContinuity.close_of_agree e q.pos
  obtain ⟨x,p,_⟩ := (PellAudit.both n).1
  have u := h x q ⟨n,Nat.le_refl _,p⟩ ⟨n,Nat.le_refl _,rfl⟩
  obtain ⟨l,r⟩ := bounded p
  constructor
  · apply order
    intro z
    apply u.2
    apply scale q.pos
    have y := rightScale x.pos z
    have w := rightScale q.pos l
    rw [timesComm q.d x.d] at y
    have t := orderJoin (tri y w) (refl (-(q.v*x.d)))
    rw [distributeLeft,Int.one_mul] at t
    rw [comm (q.v*x.d) x.d,asc,inverse,Int.add_zero] at t
    exact t
  apply order
  intro z
  apply u.1
  unfold RelationalTail.Sep
  rw [timesComm x.d q.d]
  apply scale q.pos
  have v := rightScale x.pos (show 2*q.d+1≤q.v from z)
  have w := rightScale q.pos r
  rw [slide 2,timesComm x.d q.d] at w
  rw [distributeLeft,Int.one_mul,slide] at v
  have t := orderJoin (tri (orderJoin w (refl x.d)) v) (refl (-(x.v*q.d)))
  rw [comm (x.v*q.d) x.d,asc,inverse,Int.add_zero] at t
  exact t

theorem irrational (q : Value) : ¬Agree Pell (constant q) := by
  intro e
  obtain ⟨m,t⟩ := PellGauge.positive_radius q (enclosed e)
  obtain ⟨n,g⟩ := NamedContinuity.close_of_agree e (positive m)
  have near {x : Value} (p : Pell n x) : PellGauge.near q x m := by
    have h := g x q ⟨n,Nat.le_refl _,p⟩ ⟨n,Nat.le_refl _,rfl⟩
    change Near (Int.ofNat m+1) x q at h
    unfold Near RelationalTail.Sep at h
    rw [timesComm x.d q.d] at h
    unfold PellGauge.near
    constructor <;> omega
  obtain ⟨⟨x,i,r⟩,⟨y,j,s⟩⟩ := PellAudit.both n
  have d := (t x (bounded i) (near i)).symm.trans (t y (bounded j) (near j))
  rw [r,s] at d
  exact noLt (weak (positive 0)) (d.mp (by decide))

theorem fixture (a b : Value) :
    LevelPoint.Pointwise (RealLinear.P Pell) (RealLinear.density Pell) a b ∧
    EndpointTest.Supplied (RealLinear.P Pell) a b ∧
    ReadingLevels.Valid (RealLinear.density Pell) a b :=
  ⟨RealLinear.pointwise PellAudit.supply PellAudit.input_cauchy, RealLinear.supplied PellAudit.supply,
    RealLinear.valid PellAudit.supply PellAudit.input_cauchy⟩

theorem unit (bar : GaugeBar.Bar (atom 0) (atom 1)) :
    ∀ p, (Lower (ReadingLevels.rows (RealLinear.density Pell) (atom 0) (atom 1)) p ↔ Lower Pell p) ∧
      (Upper (ReadingLevels.rows (RealLinear.density Pell) (atom 0) (atom 1)) p ↔ Upper Pell p) :=
  RealLinear.unit PellAudit.supply PellAudit.input_cauchy bar

theorem no_exact_pair (x q : Value) :
    ¬Agree (ReverseLocal.atPoint (RealLinear.density Pell) x) (constant q) := by
  intro h
  have lift {m : Nat} {y : Value} (g : Late Pell m y) :
      Late (ReverseLocal.atPoint (RealLinear.density Pell) x) m y := by
    obtain ⟨i,e,v⟩ := g
    exact ⟨i,e,x,rfl,v⟩
  apply irrational q
  constructor
  · intro k p
    obtain ⟨n,r⟩ := h.1 k p
    exact ⟨n,fun _ _ u v => r _ _ (lift u) v⟩
  intro k p
  obtain ⟨n,r⟩ := h.2 k p
  exact ⟨n,fun _ _ u v => r _ _ u (lift v)⟩

#print axioms no_exact_pair
#print axioms bounded
#print axioms irrational
#print axioms fixture
#print axioms unit
end PellLinear
