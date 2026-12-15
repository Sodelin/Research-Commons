import MeshCutObstruction0905
set_option autoImplicit false
namespace PointwiseReverseObstruction0910
open ModulusZone (Value)
open LocalGaugeCancellation (Local Mesh)
open PellGauge (a b)
open MovingWindow (Near atom)
open WindowSlope (le area)
open AdjacentSplice (Same delta)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open PellAudit (bit defect)

variable {x y z : Value}

private theorem trans (h : le x y) (q : le y z) : le x z := by
  have v := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at v
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri v s)

def Zero : Value → Value → Prop := fun _ v => v=atom 0

private theorem ins {t : Value} (l : le a t) (u : le t b) : PellGauge.inside t := by
  change 1*t.d ≤ t.v*1 at l
  change t.v*1 ≤ 2*t.d at u
  rw [Int.one_mul,Int.mul_one] at l
  rw [Int.mul_one] at u
  exact ⟨l,u⟩

private theorem near {x y : Value} {m : Nat} (h : Near (stage m) x y) :
    PellGauge.near x y m := by
  unfold Near RelationalTail.Sep stage at h
  exact ⟨(timesComm y.d x.d) ▸ Int.lt_of_not_ge h.2,Int.lt_of_not_ge h.1⟩

/-- The step primitive passes every rational point's local derivative test. -/
theorem pointwise (j : Int) (_hj : 0<j) (t : Value) (at' : le a t) (tb : le t b) :
    ∃ m, Local bit a b j t (atom 0) m := by
  obtain ⟨m,rad⟩ := PellGauge.positive_radius _ (ins at' tb)
  refine ⟨m,?_⟩
  intro x y ax xy yb xt ty xt' ty'
  have lexy : le x y := weak xy
  have xb : le x b := trans lexy yb
  have ay : le a y := trans ax lexy
  have sx := rad x (ins ax xb) ((near ⟨xt'.2,xt'.1⟩))
  have sy := rad y (ins ay yb) (near ty')
  have eq : bit x=bit y := by
    unfold bit
    by_cases s : defect t<0
    · rw [if_pos (sx.mp s),if_pos (sy.mp s)]
    · rw [if_neg (fun q=>s (sx.mpr q)), if_neg (fun q=>s (sy.mpr q))]
  refine ⟨atom 0,?_,?_⟩
  · unfold CompletedPacket.increment
    rw [eq]
    unfold bit
    split <;> simp [Same,area,atom,EndpointMotion.add,
      AdjacentSplice.plus,OrientedCut.neg]
  · simp [Near,RelationalTail.Sep,atom]

private theorem zero_read {x y v : Value} {R : Value → Value → Nat → Prop} {k : Int}
    (h : Mesh Zero R k x y v) : v.v=0 := by
  induction h with
  | leaf _ _ _ _ tag _ _ _ =>
    unfold Zero at tag
    rw [tag]
    exact Int.mul_zero _
  | join _ _ ih jh =>
    change _ * _ + _ * _ = 0
    rw [ih,jh,Int.zero_mul,Int.zero_mul,Int.zero_add]

theorem impossible (k : Int) (v : Value) :
    ¬ Mesh Zero (Local bit a b 2) k a b v := by
  intro p
  have h := (LocalGaugeCancellation.allowance bit (j:=2) (by decide) (fun _ _ _ q=>q) p
    (SignedOrderCore.refl _) (SignedOrderCore.refl _)).2
  have bz : CompletedPacket.increment bit a b = atom 1 := rfl
  have area2 : area a b (GaugeLedger.unit (j:=2) (by decide)) = ⟨1,2,by decide⟩ := rfl
  rw [bz,area2] at h
  change 1*(v.d*2) ≤ (v.v*2+1*v.d)*1 at h
  rw [zero_read p,Int.zero_mul,Int.zero_add,Int.one_mul,Int.mul_one,Int.one_mul] at h
  have pos := v.pos
  omega

theorem integrable : OrdinaryFreeSeam.Integrates Zero a b := by
  have supply : RelationalTail.Supply (OrdinaryTag.ordinary Zero a b) :=
    OrdinaryTag.supply.mpr ⟨by show (1:Int)<2; decide,fun t p q at' tb pt tq => ⟨t,atom 0,at',tb,pt,tq,rfl⟩⟩
  have zeroSum {n : Int} {x y v : Value} (h : OrdinaryTag.Sum Zero n x y v) : v.v=0 := by
    induction h with
    | leaf _ _ _ _ tag =>
      unfold Zero at tag
      rw [tag]
      exact Int.mul_zero _
    | join _ _ ih jh =>
      change _ * _ + _ * _ = 0
      rw [ih,jh,Int.zero_mul,Int.zero_mul,Int.zero_add]
  have c : RelationalTail.Cauchy (OrdinaryTag.ordinary Zero a b) := by
    intro k _
    refine ⟨0,?_⟩
    rintro x y ⟨n,_,hx⟩ ⟨m,_,hy⟩ bad
    unfold RelationalTail.Sep at bad
    rw [zeroSum hx,zeroSum hy,Int.zero_mul,Int.zero_mul,Int.sub_zero,Int.mul_zero] at bad
    exact SignedOrderCore.noLt bad (mulPos y.pos x.pos)
  exact ⟨supply,CleanCut.cut supply c⟩

/-- Rational derivative checks plus integrability do not imply coverage, even
    if one is free to pick any radius satisfying the actual local derivative law. -/
theorem countermodel :
    OrdinaryFreeSeam.Integrates Zero a b ∧
    (∀ j : Int, 0<j → ∀ t, le a t → le t b → ∃ m, Local bit a b j t (atom 0) m) ∧
    ¬ LocalGaugeCancellation.Covered Zero bit a b := by
  refine ⟨integrable,pointwise,?_⟩
  intro h
  obtain ⟨v,p⟩ := h 2 (by decide) 0 a b (SignedOrderCore.refl _) (by show (1:Int)<2; decide) (SignedOrderCore.refl _)
  exact impossible _ _ p

#print axioms integrable
#print axioms countermodel
#print axioms pointwise
#print axioms impossible
end PointwiseReverseObstruction0910
