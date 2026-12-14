import IncrementRecovery
import JetReverse
set_option autoImplicit false
namespace IncrementFTC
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
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {D : Changes}

open RationalProgram (Form Tree verify eval sound)
open ReverseResidual1943 (gain gain_pos)
open JetFTC (derivative inc)
variable {f : Form} {tree : Tree}

def evaluated (f : Form) : Graph := fun x u => u = eval f x

theorem instance_bound (cert : verify a b tree f=true) :
    Secants (changes (evaluated f)) (derivative f) a b := by
  intro k hk
  have g := mulPos hk (gain_pos (sound cert))
  refine ⟨_,g,?_⟩
  rintro x y t _ v ax xy yb small edge ⟨u,w,p,q,rfl⟩ tag
  change u=eval f x at p
  change w=eval f y at q
  subst u; subst w
  have xb : le x b := by
    apply unscale y.pos
    have r := scale b.pos (weak xy)
    have t := scale x.pos yb
    simp only [slide,switch,timesComm] at r t ⊢
    exact tri r t
  have ay : le a y := by
    apply unscale x.pos
    have r := scale y.pos ax
    have t := scale a.pos (weak xy)
    simp only [slide,switch,timesComm] at r t ⊢
    exact tri r t
  let z := RawRatio.rising x y (inc f x y) xy
  have H := sound cert
  have A := JetFTC.aligned H ⟨ax,xb⟩ ⟨ay,yb⟩
  have D : ReverseResidual1943.rawSame (ReverseResidual1943.slope f x y) (z.v,z.d) := by
    dsimp only [ReverseResidual1943.rawSame,JetFTC.chord] at A
    dsimp only [ReverseResidual1943.rawSame,z,RawRatio.rising]
    rw [timesComm (inc f x y).d (delta y x)]
    exact A
  have N : Near (k*gain a b f) x y :=
    ⟨small,fun bad => noLt (weak xy) (RelationalTail.pos g bad)⟩
  have r : ReverseResidual1943.sharp k (ReverseResidual1943.slope f x y)
      (ReverseResidual1943.formal f t.d t.v) := by
    rcases edge with eq|eq <;> rw [eq]
    · exact (ReverseResidual1943.analytic cert ⟨ax,xb⟩ ⟨ay,yb⟩ hk
        (fun e => noLt (show y.v*x.d ≤ x.v*y.d by rw [e];exact refl _) xy) N).2.2
    exact JetFTC.flip (ReverseResidual1943.analytic cert ⟨ay,yb⟩ ⟨ax,xb⟩ hk
      (fun e => noLt (show y.v*x.d ≤ x.v*y.d by rw [e];exact refl _) xy) ⟨N.2,N.1⟩).2.2
  have R := JetFTC.pass r D tag (Int.ne_of_gt z.pos) (Int.ne_of_gt v.pos)
  change k*ReverseResidual1943.absI (z.v*v.d-v.v*z.d) < ReverseResidual1943.absI (z.d*v.d) at R
  rw [show ReverseResidual1943.absI (z.d*v.d)=z.d*v.d from Int.natAbs_of_nonneg (weak (mulPos z.pos v.pos))] at R
  have s {r : Int} (p : r≤ReverseResidual1943.absI (z.v*v.d-v.v*z.d)) : k*r < z.d*v.d :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left p (weak hk)) R
  change Near k z v
  constructor
  · apply Int.not_le_of_gt
    exact s (by unfold ReverseResidual1943.absI; omega)
  apply Int.not_le_of_gt
  rw [Int.mul_comm v.d z.d]
  exact s Int.le_natAbs

theorem instance_recover (cert : verify a b tree f=true) (ab : lt a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Supply (ordinary (derivative f) x y) ∧ IsCut (ordinary (derivative f) x y) ∧
      At (ordinary (derivative f) x y) (inc f x y) :=
  recover (P:=evaluated f) ab (fun _ _ _ => ⟨_,rfl⟩) (JetFTC.dense (sound cert) (refl _) (refl _))
    (instance_bound cert) ax xy yb rfl rfl

#print axioms instance_bound
#print axioms instance_recover
end IncrementFTC
