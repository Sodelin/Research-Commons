import CommonStockBracket2215
import HybridRootChain2305
set_option autoImplicit false
namespace CoefficientPole.DyadicFrontierWidth2310
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open RelationalTail (Sep mid)
open WindowSlope (le)
open CommonStockBracket2215 (Cell low high left right walk ofEndpoints)

theorem carryMid {x y a b : Value} (X : Same x a) (Y : Same y b) :
    Same (mid x y) (mid a b) := by
  have H := GaugeReplay.carryAdd X Y
  change (x.v*y.d+y.v*x.d)*(a.d*b.d) = (a.v*b.d+b.v*a.d)*(x.d*y.d) at H
  change (x.v*y.d+y.v*x.d)*(2*(a.d*b.d)) =
    (a.v*b.d+b.v*a.d)*(2*(x.d*y.d))
  calc
    _ = 2*((x.v*y.d+y.v*x.d)*(a.d*b.d)) := by ac_rfl
    _ = 2*((a.v*b.d+b.v*a.d)*(x.d*y.d)) := by rw [H]
    _ = _ := by ac_rfl

def rawWalk (a b : Value) : List Bool → Value × Value
  | [] => (a,b)
  | s::ss => if s then rawWalk (mid a b) b ss else rawWalk a (mid a b) ss

theorem sameWalk {a b : Value} (c : Cell) (A : Same (low c) a) (B : Same (high c) b)
    (path : List Bool) :
    Same (low (walk c path)) (rawWalk a b path).1 ∧
      Same (high (walk c path)) (rawWalk a b path).2 := by
  induction path generalizing a b c with
  | nil => exact ⟨A,B⟩
  | cons s ss I =>
    have M := carryMid A B
    have C := CommonStockBracket2215.same_children c
    cases s
    · exact I (left c) (same_trans C.1.1 A) (same_trans C.1.2 M)
    · exact I (right c) (same_trans C.2.1 M) (same_trans C.2.2 B)

theorem sepWidth (a b : Value) (O : le a b) (path : List Bool) (k : Int) :
    let ab := rawWalk a b path
    Sep k ab.1 ab.2 ↔
      (2:Int)^path.length*(a.d*b.d) ≤ k*(b.v*a.d-a.v*b.d) := by
  let c := ofEndpoints a b O
  have A := CommonStockBracket2215.rootEndpoints a b O
  have S := sameWalk c A.1 A.2 path
  let t := walk c path
  have T := CommonStockBracket2215.stock c path
  dsimp only
  constructor
  · intro H
    have E := GaugeReplay.carrySep S.1.symm S.2.symm H
    have V := (CommonStockBracket2215.sep_exact k t).mp E
    change t.D ≤ k*(t.R-t.L) at V
    rwa [T.1,T.2] at V
  · intro H
    apply GaugeReplay.carrySep S.1 S.2
    apply (CommonStockBracket2215.sep_exact k t).mpr
    rw [T.1,T.2]
    exact H

def paths : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (paths n).map (false::·) ++ (paths n).map (true::·)

theorem pathCard (n : Nat) : (paths n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n I =>
    simp only [paths,List.length_append,List.length_map,I,Nat.pow_succ]
    omega

theorem fullDepth {n : Nat} {P : List Bool} (H : P∈paths n) : P.length=n := by
  induction n generalizing P with
  | zero => rw [paths,List.mem_singleton] at H; simp [H]
  | succ n I =>
    simp only [paths,List.mem_append,List.mem_map] at H
    rcases H with ⟨u,U,rfl⟩|⟨u,U,rfl⟩ <;> simp [I U]

theorem fullFrontierNarrow (a b : Value) (O : le a b) (k : Int) (n : Nat)
    (W : k*(b.v*a.d-a.v*b.d) < (2:Int)^n*(a.d*b.d)) :
    ∀ P∈paths n, let ab := rawWalk a b P; ¬ Sep k ab.1 ab.2 := by
  intro P H
  have B := sepWidth a b O P k
  dsimp only at B ⊢
  rw [B,fullDepth H]
  exact Int.not_le.mpr W

#print axioms sameWalk
#print axioms sepWidth
#print axioms fullFrontierNarrow
#print axioms pathCard
end CoefficientPole.DyadicFrontierWidth2310
