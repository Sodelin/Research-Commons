import LocalSpotMean0235
set_option autoImplicit false
namespace CoefficientPole.SpotMeshAnchor0250
open ModulusZone (Value)
open MovingWindow (Near)
open AdjacentSplice (Same)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open CutAudit (lt)
open StepMesh (Grid ordered)
open MixedMesh (Read)
open FreeSeam (Block)
open GaugeReplay (carryLe)
open RationalMeshMean0235 (mean positiveGap)
open SymbolicResidual0015 (disp)
open RationalProgram (inv)
open EndpointMotion (add)
local notation "M" => RealLinear.mul

private theorem areaLe {y z u v : Value} (YZ : le y z) (UV : le u v) :
    le (area y z u) (area y z v) := by
  let d := AdjacentSplice.delta z y
  have P := Int.mul_le_mul_of_nonneg_left UV
    (Int.mul_nonneg (Int.sub_nonneg_of_le YZ) (Int.le_of_lt (Int.mul_pos z.pos y.pos)))
  change d*u.v*((z.d*y.d)*v.d)≤d*v.v*((z.d*y.d)*u.d)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using P

private theorem sumLe {p q r s : Value} (P : le p r) (Q : le q s) :
    le (add p q) (add r s) := by
  change p.v*r.d≤r.v*p.d at P
  change q.v*s.d≤s.v*q.d at Q
  have H := Int.mul_le_mul_of_nonneg_right P (Int.le_of_lt (Int.mul_pos q.pos s.pos))
  have I := Int.mul_le_mul_of_nonneg_right Q (Int.le_of_lt (Int.mul_pos p.pos r.pos))
  simpa only [le,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,Int.mul_assoc,
    Int.mul_comm,Int.mul_left_comm] using Int.add_le_add H I

private theorem readings {G : Value → Value → Prop} {a b y z w l r : Value} {k : Int}
    {g : Grid k y z} (R : Read G a b g w)
    (H : ∀ p t v, le y p → le p z → InWindow t a b → Near k p t → G t v → le l v ∧ le v r) :
    le (area y z l) w ∧ le w (area y z r) := by
  induction R with
  | @leaf y z v YZ _ T =>
    obtain ⟨t,AT,TB,G,J⟩ := T
    have L := H y t v (SignedOrderCore.refl _) YZ ⟨AT,TB⟩ (J y (SignedOrderCore.refl _) YZ) G
    exact ⟨areaLe YZ L.1,areaLe YZ L.2⟩
  | @join y p z u v A B _ _ IA IB =>
    have YP := ordered A
    have PZ := ordered B
    have L := IA (fun t c w YT TP C TC G => H t c w YT (Spike.Stack.transV TP PZ) C TC G)
    have R := IB (fun t c w PT TZ C TC G => H t c w (Spike.Stack.transV YP PT) TZ C TC G)
    exact ⟨carryLe (GaugeLedger.telescope y p z l) rfl (sumLe L.1 R.1),
      carryLe rfl (GaugeLedger.telescope y p z r) (sumLe L.2 R.2)⟩

private theorem scaleMean {y z w : Value} (YZ : lt y z) :
    Same (area y z (mean y z w)) w := by
  let d := disp y z
  rw [TernarySecantControl0215.areaEq]
  refine AdjacentSplice.same_trans ?_ (CancelledHoleAudit2325.cancel_mul_inv d w (Int.ne_of_gt (positiveGap YZ)))
  simp only [RationalMeshMean0235.mean,d,Same,RealLinear.mul,Int.mul_assoc]

private theorem reflect {y z u v : Value} (YZ : lt y z) (H : le (area y z u) (area y z v)) : le u v := by
  rw [TernarySecantControl0215.areaEq,TernarySecantControl0215.areaEq] at H
  let d := disp y z
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (positiveGap YZ) d.pos)
  change (d.v*u.v)*(d.d*v.d)≤(d.v*v.v)*(d.d*u.d) at H
  simpa only [le,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using H

private theorem rounded {m d : Value} {e : Int} (E : 0<e)
    (L : le (GaugeBalls.low d (2*e) (Int.mul_pos (by decide) E)) m)
    (R : le m (GaugeBalls.high d (2*e) (Int.mul_pos (by decide) E))) : Near e m d := by
  have P := Int.mul_pos m.pos d.pos
  change ((2*e)*d.v-d.d)*m.d≤m.v*((2*e)*d.d) at L
  change m.v*((2*e)*d.d)≤((2*e)*d.v+d.d)*m.d at R
  have W : m.v*((2*e)*d.d)=(2*e)*(m.v*d.d) := by ac_rfl
  rw [Int.sub_mul,Int.mul_assoc (2*e) d.v m.d,Int.mul_comm d.d m.d,W] at L
  rw [Int.add_mul,Int.mul_assoc (2*e) d.v m.d,Int.mul_comm d.d m.d,W] at R
  have A : (2*e)*(d.v*m.d-m.v*d.d)≤m.d*d.d := by
    rw [Int.mul_sub]
    omega
  have B : (2*e)*(m.v*d.d-d.v*m.d)≤m.d*d.d := by
    rw [Int.mul_sub]
    omega
  constructor
  · intro H
    change m.d*d.d≤e*(d.v*m.d-m.v*d.d) at H
    have K : 2*(m.d*d.d)≤m.d*d.d := by
      calc
        _ ≤ 2*(e*(d.v*m.d-m.v*d.d)) := Int.mul_le_mul_of_nonneg_left H (by decide)
        _ = (2*e)*(d.v*m.d-m.v*d.d) := (Int.mul_assoc ..).symm
        _ ≤ _ := A
    omega
  · intro H
    change d.d*m.d≤e*(m.v*d.d-d.v*m.d) at H
    rw [Int.mul_comm d.d m.d] at H
    have K : 2*(m.d*d.d)≤m.d*d.d := by
      calc
        _ ≤ 2*(e*(m.v*d.d-d.v*m.d)) := Int.mul_le_mul_of_nonneg_left H (by decide)
        _ = (2*e)*(m.v*d.d-d.v*m.d) := (Int.mul_assoc ..).symm
        _ ≤ _ := B
    omega

/-- A local anchor may depend on the fixed rational expansion-center and
    on an independently selected completed ordinate. The anchor controls
    genuine and nearby off-cell tags, even with zero-width leaves. -/
theorem block {G : Value → Value → Prop} {a b y z w v : Value} {k e : Int}
    (YZ : lt y z) (E : 0<e) (B : Block G a b k y z w)
    (H : ∀ p t u, le y p → le p z → InWindow t a b → Near k p t → G t u → Near (2*e) u v) :
    Near e (mean y z w) v := by
  obtain ⟨g,R⟩ := B
  have E2 := Int.mul_pos (by decide : (0:Int)<2) E
  have T := readings R (l:=GaugeBalls.low v (2*e) E2) (r:=GaugeBalls.high v (2*e) E2)
    (fun p t u YP PZ WT PT G =>
      let A := (GaugeBalls.interval E2).mpr (H p t u YP PZ WT PT G)
      ⟨Int.le_of_lt A.1,Int.le_of_lt A.2⟩)
  have S := scaleMean (w:=w) YZ
  exact rounded E (reflect YZ (carryLe rfl S.symm T.1)) (reflect YZ (carryLe S.symm rfl T.2))

#print axioms block
end CoefficientPole.SpotMeshAnchor0250
