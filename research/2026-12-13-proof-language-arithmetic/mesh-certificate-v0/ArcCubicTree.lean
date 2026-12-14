import ArcCubicGain
set_option autoImplicit false
namespace ArcCubicTree
open QuarterArcBridge (den)
open ContourImaginary (half)
open ArcCubicGain (cube gain cubic_debit nonneg_sq)

def RawReceipt (d R a b v : Int) : Prop := (den d a*den d b)*v=R*half d a b

theorem den_pos (d z : Int) (hd : 0<d) : 0<den d z :=
  Int.add_pos_of_pos_of_nonneg (Int.mul_pos hd hd) (nonneg_sq z)

theorem split_receipt (d R a b c x y z : Int)
    (hd : 0<d) (hR : 0≤R) (ab : a≤b) (bc : b≤c)
    (hx : RawReceipt d R a b x) (hy : RawReceipt d R b c y)
    (hz : RawReceipt d R a c z) :
    0≤x+y-z ∧
    (3*cube d)*(x+y-z)≤4*R*(cube (c-a)-cube (b-a)-cube (c-b)) := by
  let D := den d a*den d b*den d c
  have hp : 0<D := Int.mul_pos (Int.mul_pos (den_pos d a hd) (den_pos d b hd)) (den_pos d c hd)
  have X : x*D=R*(half d a b*den d c) := by
    unfold D
    calc
      _ = ((den d a*den d b)*x)*den d c := by simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      _ = _ := by rw [hx,Int.mul_assoc]
  have Y : y*D=R*(half d b c*den d a) := by
    unfold D
    calc
      _ = ((den d b*den d c)*y)*den d a := by simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      _ = _ := by rw [hy,Int.mul_assoc]
  have Z : z*D=R*(half d a c*den d b) := by
    unfold D
    calc
      _ = ((den d a*den d c)*z)*den d b := by simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      _ = _ := by rw [hz,Int.mul_assoc]
  have e : (x+y-z)*D=R*gain d a b c := by
    unfold gain
    rw [Int.sub_mul,Int.add_mul,X,Y,Z,Int.mul_sub,Int.mul_add]
  obtain ⟨p,k⟩ := cubic_debit d a b c hd ab bc
  have p' := Int.mul_nonneg hR p
  rw [←e] at p'
  have k' := Int.mul_le_mul_of_nonneg_left k hR
  change R*((3*cube d)*gain d a b c) ≤ R*(4*(cube (c-a)-cube (b-a)-cube (c-b))*D) at k'
  have left : R*((3*cube d)*gain d a b c) = ((3*cube d)*(x+y-z))*D := by
    rw [Int.mul_left_comm,←e,←Int.mul_assoc]
  have right : R*(4*(cube (c-a)-cube (b-a)-cube (c-b))*D) =
    (4*R*(cube (c-a)-cube (b-a)-cube (c-b)))*D := by
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  rw [left,right] at k'
  constructor
  · apply Int.le_of_not_gt
    intro h
    have z' := Int.mul_lt_mul_of_pos_right h hp
    rw [Int.zero_mul] at z'
    omega
  · apply Int.le_of_not_gt
    intro h
    have z' := Int.mul_lt_mul_of_pos_right h hp
    omega

-- Both the old value and every final leaf read share the supplied stock.
-- The tree is a finite subdivision certificate, not a time evolution.
inductive Patch (d R : Int) : Int → Int → Int → Int → Int → Prop
  | leaf {a c v : Int} :
      a≤c → RawReceipt d R a c v → Patch d R a c v v (cube (c-a))
  | branch {a b c x y z L K CL CK : Int} :
      a≤b → b≤c → RawReceipt d R a c z →
      Patch d R a b x L CL → Patch d R b c y K CK →
        Patch d R a c z (L+K) (CL+CK)

theorem parent_receipt {d R a c v s q : Int} (p : Patch d R a c v s q) :
    RawReceipt d R a c v := by
  cases p with
  | leaf _ h => exact h
  | branch _ _ h _ _ => exact h

theorem patch_bound {d R a c v total debit : Int}
    (hd : 0<d) (hR : 0≤R) (p : Patch d R a c v total debit) :
    0≤total-v ∧ (3*cube d)*(total-v)≤4*R*(cube (c-a)-debit) := by
  induction p with
  | leaf _ _ => simp [Int.le_refl]
  | @branch a b c x y z L K CL CK hab hbc hz p1 p2 ih1 ih2 =>
    obtain ⟨n,e⟩ := split_receipt d R a b c x y z hd hR hab hbc
      (parent_receipt p1) (parent_receipt p2) hz
    obtain ⟨l,lu⟩ := ih1
    obtain ⟨r,ru⟩ := ih2
    constructor
    · omega
    · simp only [Int.mul_add,Int.mul_sub] at e lu ru ⊢
      omega

theorem patch_debit_nonneg {d R a c v tot debit : Int}
    (p : Patch d R a c v tot debit) : 0≤debit := by
  induction p with
  | @leaf a c v h _ =>
    have e : 0≤c-a := by omega
    exact Int.mul_nonneg (Int.mul_nonneg e e) e
  | branch _ _ _ _ _ a b => exact Int.add_nonneg a b

theorem cube_cap (w H : Int) (nw : 0≤w) (wh : w≤H) : cube w≤(H*H)*w := by
  unfold cube
  have h := Int.le_trans (Int.mul_le_mul_of_nonneg_right wh nw)
    (Int.mul_le_mul_of_nonneg_left wh (Int.le_trans nw wh))
  exact Int.mul_le_mul_of_nonneg_right h nw

theorem width_total (nodes : Nat → Int) (n : Nat) :
    QuarterArcBridge.total (fun i => nodes (i+1)-nodes i) n=nodes n-nodes 0 := by
  induction n with
  | zero => simp [QuarterArcBridge.total]
  | succ n ih => simp only [QuarterArcBridge.total,ih]; omega

-- For an entire arbitrary grid covered by local subdivision certificates,
-- the normalized increase is at most four thirds of physical mesh squared.
theorem grid_quadratic_budget (nodes parent child debit : Nat → Int) (n : Nat)
    (d R H : Int) (hd : 0<d) (hR : 0≤R)
    (ends : nodes 0=0 ∧ nodes n=d)
    (range : ∀ i, i<n → nodes i≤nodes (i+1) ∧ nodes (i+1)-nodes i≤H)
    (cert : ∀ i, i<n → Patch d R (nodes i) (nodes (i+1)) (parent i) (child i) (debit i)) :
    let diff := QuarterArcBridge.total child n-QuarterArcBridge.total parent n;
    0≤diff ∧ (3*cube d)*diff≤(4*R*(H*H))*d := by
  dsimp only
  have p (i : Nat) (hi : i<n) := patch_bound hd hR (cert i hi)
  constructor
  · have e := QuarterArcBridge.total_le parent child n (fun i hi => by
      have h := (p i hi).1
      omega)
    omega
  · calc
      _ = QuarterArcBridge.total (fun i => (3*cube d)*(child i-parent i)) n :=
        by rw [QuarterArcBridge.total_sub,QuarterArcBridge.total_scale]
      _ ≤ QuarterArcBridge.total (fun i => (4*R*(H*H))*(nodes (i+1)-nodes i)) n := by
        apply QuarterArcBridge.total_le
        intro i hi
        have non := patch_debit_nonneg (cert i hi)
        have w := cube_cap (nodes (i+1)-nodes i) H (by have e := (range i hi).1; omega) (range i hi).2
        have b := Int.mul_le_mul_of_nonneg_left
          (show cube (nodes (i+1)-nodes i)-debit i≤(H*H)*(nodes (i+1)-nodes i) by omega)
          (Int.mul_nonneg (by decide : (0:Int)≤4) hR)
        rw [←Int.mul_assoc] at b
        exact Int.le_trans (p i hi).2 b
      _ = _ := by rw [QuarterArcBridge.total_scale,width_total,ends.1,ends.2,Int.sub_zero]

theorem normalized_grid_budget (nodes parent child debit : Nat → Int) (n : Nat)
    (d R H : Int) (hd : 0<d) (hR : 0≤R)
    (ends : nodes 0=0 ∧ nodes n=d)
    (range : ∀ i, i<n → nodes i≤nodes (i+1) ∧ nodes (i+1)-nodes i≤H)
    (cert : ∀ i, i<n → Patch d R (nodes i) (nodes (i+1)) (parent i) (child i) (debit i)) :
    let diff := QuarterArcBridge.total child n-QuarterArcBridge.total parent n;
    0≤diff ∧ (3*(d*d))*diff≤4*R*(H*H) := by
  dsimp only
  obtain ⟨a,b⟩ := grid_quadratic_budget nodes parent child debit n d R H hd hR ends range cert
  refine ⟨a,?_⟩
  apply Int.le_of_not_gt
  intro h
  have c := Int.mul_lt_mul_of_pos_right h hd
  have e : (3*(d*d))*(QuarterArcBridge.total child n-QuarterArcBridge.total parent n)*d =
      (3*cube d)*(QuarterArcBridge.total child n-QuarterArcBridge.total parent n) := by
    unfold cube
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  rw [e] at c
  exact (Int.not_lt.mpr b) c

#print axioms normalized_grid_budget
#print axioms grid_quadratic_budget
#print axioms split_receipt
#print axioms patch_bound
end ArcCubicTree
