import CubeTagIntegration
import DenseRationalSquareObstruction
set_option autoImplicit false
namespace RationalPowerTagObstruction
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (cube)
open RationalSquareObstruction (OddTag twiceOddStock)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open OrdinaryFreeSeam (Integrates)
open RationalDensity (Dense)
open OrdinaryTag (ordinary Sum)

private theorem bits (n : Nat) : n%2=0 ∨ n%2=1 := by
  have h := Nat.mod_lt n (by decide : 0<2)
  cases e : n%2 with
  | zero => exact .inl rfl
  | succ k =>
    cases k with
    | zero => exact .inr rfl
    | succ k =>
      rw [e] at h
      exact False.elim (Nat.not_lt_of_ge
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) h)

private theorem pow_mod_two (u k : Nat) : u^k%2 = (u%2)^k%2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mod (u^k),Nat.mul_mod ((u%2)^k),ih,Nat.mod_mod]

/-- Exact valuation obstruction for every exponent at least two,
    independent of the unreduced numerator and denominator. -/
theorem not_power (k u v a b : Nat) (hk : 2≤k) (hv : 0<v) (ha : a%2=1) (hb : b%2=1) :
    u^k*b ≠ (2*a)*v^k := by
  induction v using Nat.strongRecOn generalizing u with
  | ind v ih =>
    intro eq
    have ue : u%2=0 := by
      rcases bits u with p|p
      · exact p
      have e := congrArg (fun z : Nat=>z%2) eq
      dsimp only at e
      rw [Nat.mul_mod (u^k) b 2, pow_mod_two u k,p,Nat.one_pow,hb,
        Nat.mul_mod (2*a) (v^k) 2,Nat.mul_mod 2 a 2] at e
      simp only [Nat.reduceMod,Nat.zero_mul] at e
      exact False.elim ((by decide : (1:Nat)≠0) e)
    have U := Nat.mod_add_div u 2
    rw [ue,Nat.zero_add] at U
    have E : (2^k)*((u/2)^k*b)=(2*a)*v^k := by
      rw [←Nat.mul_assoc,←Nat.mul_pow,U,eq]
    have ve : v%2=0 := by
      rcases bits v with p|p
      · exact p
      have D : a*v^k = (2^(k-1))*((u/2)^k*b) := by
        apply Nat.mul_left_cancel (n:=2) (by decide)
        rw [←Nat.mul_assoc 2 a,←E,←Nat.mul_assoc 2 (2^(k-1)),
          ←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.le_trans (by decide : 1≤2) hk)]
      have e := congrArg (fun z : Nat=>z%2) D
      dsimp only at e
      rw [Nat.mul_mod a (v^k) 2, pow_mod_two v k,p,Nat.one_pow,ha,
        Nat.mul_mod (2^(k-1)) ((u/2)^k*b) 2, pow_mod_two 2 (k-1)] at e
      have z : 0<k-1 := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1<2) hk)
      simp only [Nat.reduceMod,Nat.zero_pow z,Nat.zero_mul] at e
      exact False.elim ((by decide : (1:Nat)≠0) e)
    have V := Nat.mod_add_div v 2
    rw [ve,Nat.zero_add] at V
    have vp : 0<v/2 := Nat.pos_of_ne_zero (fun h=>Nat.ne_of_gt hv (by rw [h,Nat.mul_zero] at V; exact V.symm))
    apply ih (v/2) (Nat.div_lt_self hv (by decide)) (u/2) vp
    apply Nat.mul_left_cancel (n:=2^k) (Nat.pow_pos (by decide))
    calc
      _ = (2*a)*v^k := E
      _ = (2*a)*(2^k*(v/2)^k) := by rw [←Nat.mul_pow,V]
      _ = _ := by simp only [Nat.mul_assoc,Nat.mul_left_comm]

theorem no_cube_tag (x t : Value) (h : OddTag x) : ¬Same (cube t) x := by
  intro p
  obtain ⟨a,b,hb,ha,odd,e⟩ := h
  have q := same_trans p e
  change (t.v*t.v*t.v)*Int.ofNat b = Int.ofNat (2*a)*(t.d*t.d*t.d) at q
  have z := congrArg Int.natAbs q
  simp only [Int.natAbs_mul,Int.natAbs_ofNat] at z
  exact not_power 3 t.v.natAbs t.d.natAbs a b (by decide)
    (Int.natAbs_pos.mpr (Int.ne_of_gt t.pos)) ha odd (by
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using z)

theorem no_cube_mesh {G : RationalDensity.Graph} (h : ∀ x v,G x v→OddTag x)
    {k : Int} {a b v : Value} (p : Sum (CubeTagIntegration.pull G) k a b v) : False := by
  induction p with
  | leaf _ _ _ _ e =>
    obtain ⟨z,v,g,e,_⟩ := e
    exact no_cube_tag z _ (h z v g) e
  | join _ _ e _ => exact e

private theorem lelt {x y z : Value} (h : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos h
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem ltle {x y z : Value} (h : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos h
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

open DenseRationalSquareObstruction (graph odd_between)

theorem positive_dense (c a b : Value) (A : le (atom 1) a) (AB : lt a b) :
    Dense (graph c) a b := by
  intro t p q at' tb pt tq
  have al : ∃ l, le a l ∧ le p l ∧ lt l b ∧ lt l q := by
    by_cases h : p.v*a.d<a.v*p.d
    · exact ⟨a,refl _,weak h,AB,lelt at' tq⟩
    · exact ⟨p,order h,refl _,ltle pt tb,
        CutHost.embed.mp (CutHost.trans (CutHost.embed.mpr pt) (CutHost.embed.mpr tq))⟩
  obtain ⟨l,al,pl,lb,lq⟩ := al
  have h := Spike.Stack.transV A al
  change 1*l.d≤l.v*1 at h
  rw [Int.one_mul,timesComm l.v 1,Int.one_mul] at h
  have L := tri (weak l.pos) h
  by_cases h' : q.v*b.d<b.v*q.d
  · obtain ⟨z,lz,zq,g⟩ := odd_between l q L lq
    exact ⟨z,c,weak (lelt al lz),
      weak (CutHost.embed.mp (CutHost.trans (CutHost.embed.mpr zq) (CutHost.embed.mpr h'))),
      lelt pl lz,zq,g,rfl⟩
  · obtain ⟨z,lz,zb,g⟩ := odd_between l b L lb
    exact ⟨z,c,weak (lelt al lz),weak zb,lelt pl lz,ltle zb (order h'),g,rfl⟩

theorem dense_cube_failure :
    Integrates (graph (atom 1)) (atom 1) (atom 8) ∧
    ¬ RelationalTail.Supply (ordinary (CubeTagIntegration.pull (graph (atom 1))) (atom 1) (atom 2)) := by
  constructor
  · have h : lt (atom 1) (atom 8) := by change (1:Int)<8; decide
    exact DenseConstantIntegral.integrates h (positive_dense _ _ _ (refl _) h) (fun _ _ g=>g.2)
  · intro H
    obtain ⟨_,_,_,p⟩ := H 0
    exact no_cube_mesh (fun _ _ h=>h.1) p

#print axioms positive_dense
#print axioms dense_cube_failure
#print axioms not_power
#print axioms no_cube_tag
#print axioms no_cube_mesh
end RationalPowerTagObstruction
