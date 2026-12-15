import RawRowScale2115
set_option autoImplicit false
namespace CoefficientPole.BernsteinHomogeneous2120
open BernsteinSplitGeneric2040 (left right reverse scaled)
open BernsteinTimesRight (push)
open BernsteinAffineCompile2050 (timesLeft controls)

theorem left_scale (d : Nat) (c : Nat → Int) (g : Int) (i : Nat) :
    left d (fun j => g*c j) i = g*left d c i := by
  rw [left,left,scaled]
  ac_rfl

theorem reverse_scale (d : Nat) (c : Nat → Int) (g : Int) (i : Nat) :
    reverse d (fun j => g*c j) i = g*reverse d c i := rfl

theorem right_scale (d : Nat) (c : Nat → Int) (g : Int) (i : Nat) :
    right d (fun j => g*c j) i = g*right d c i :=
  left_scale d (reverse d c) g (d-i)

theorem push_scale (c : Nat → Int) (g : Int) (i : Nat) :
    push (fun j => g*c j) i = g*push c i := by
  cases i with
  | zero => exact (Int.mul_zero _).symm
  | succ i => simp only [push]; ac_rfl

theorem timesLeft_scale (d : Nat) (c : Nat → Int) (g : Int) (i : Nat) :
    timesLeft d (fun j => g*c j) i = g*timesLeft d c i :=
  push_scale (reverse d c) g (d+1-i)

theorem degreeScale_map (f : Int → Int) (cs : List Int) :
    BernsteinRawCompile.scale (cs.map f) = BernsteinRawCompile.scale cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,BernsteinRawCompile.scale,List.length_map,ih]

theorem affine_scale (S A B g : Int) (cs : List Int) (i : Nat) :
    controls S A B (cs.map fun x => g*x) i = g*controls S A B cs i := by
  induction cs generalizing i with
  | nil => exact (Int.mul_zero _).symm
  | cons c cs ih =>
    have F : controls S A B (cs.map fun x => g*x) = fun j => g*controls S A B cs j := funext ih
    simp only [List.map_cons,controls,List.length_map,BernsteinRawCompile.scale,degreeScale_map,F,timesLeft_scale,push_scale,Int.mul_add]
    ac_rfl

theorem compiled_scale (g : Int) (G : 0<g) (p : MasonGeneralRationalABC.Row)
    (a b : ModulusZone.Value) (i : Nat) :
    CompiledBernsteinWindow.controls a b (RawRowScale2115.scale g G p) i =
      g*CompiledBernsteinWindow.controls a b p i :=
  affine_scale _ _ _ g p.num i

theorem lastScale (g : Int) (G : g ≠ 0) (cs : List Int) :
    ListDegree.lastDegree (cs.map fun x => g*x) = ListDegree.lastDegree cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,ListDegree.lastDegree,ih]
    cases ListDegree.lastDegree cs with
    | some n => rfl
    | none =>
      by_cases C : c=0
      · simp only [C,Int.mul_zero,if_pos rfl]
      · have P : g*c≠0 := fun z => (Int.mul_eq_zero.mp z).elim G C
        rw [if_neg C,if_neg P]

theorem trimScale (g : Int) (cs : List Int) (n : Nat) :
    MasonLeadTrim.trim (cs.map fun x => g*x) n =
      (MasonLeadTrim.trim cs n).map (fun x => g*x) := by
  induction cs generalizing n with
  | nil => cases n <;> rfl
  | cons c cs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (List.cons (g*c)) (ih n)

theorem compactScale (g : Int) (G : g ≠ 0) (cs : List Int) :
    RawExactDegree.compact (cs.map fun x => g*x) =
      (RawExactDegree.compact cs).map (fun x => g*x) := by
  unfold RawExactDegree.compact
  rw [lastScale g G]
  cases ListDegree.lastDegree cs with
  | none => rfl
  | some n => exact trimScale g cs (n+1)

theorem compact_controls_positive (g : Int) (G : 0<g) (p : MasonGeneralRationalABC.Row)
    (P : 0<p.den) (a b : ModulusZone.Value) (i : Nat) :
    CompiledBernsteinWindow.controls a b (CompactEagerFTC.compact (RawRowScale2115.scale g G p)) i =
      g*CompiledBernsteinWindow.controls a b (CompactEagerFTC.compact p) i := by
  have L : 0 < (RawRowScale2115.scale g G p).den := Int.mul_pos G P
  have F : NormalizeStock2020.normalize (RawRowScale2115.scale g G p) = RawRowScale2115.scale g G p :=
    if_neg (Int.not_lt.mpr (Int.le_of_lt L))
  have H : NormalizeStock2020.normalize p = p := if_neg (Int.not_lt.mpr (Int.le_of_lt P))
  unfold CompactEagerFTC.compact
  rw [F,H]
  change controls _ _ _ (RawExactDegree.compact (p.num.map fun x => g*x)) i = _
  rw [compactScale g (Int.ne_of_gt G)]
  exact affine_scale _ _ _ g (RawExactDegree.compact p.num) i

theorem normalize_num_scale (g : Int) (G : 0<g) (p : MasonGeneralRationalABC.Row) :
    (NormalizeStock2020.normalize (RawRowScale2115.scale g G p)).num =
      (NormalizeStock2020.normalize p).num.map (fun x => g*x) := by
  have E : (RawRowScale2115.scale g G p).den = g*p.den := rfl
  unfold NormalizeStock2020.normalize
  by_cases N : p.den<0
  · rw [if_pos N,if_pos (E ▸ (Int.mul_neg_of_pos_of_neg G N))]
    change ((p.num.map fun x => g*x).map fun c => -c) = ((p.num.map fun c => -c).map fun x => g*x)
    simp only [List.map_map,Function.comp_def,Int.mul_neg]
  · have M : ¬ (RawRowScale2115.scale g G p).den < 0 := E ▸
      Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt G) (Int.not_lt.mp N))
    rw [if_neg M,if_neg N]
    rfl

theorem compact_controls (g : Int) (G : 0<g) (p : MasonGeneralRationalABC.Row)
    (a b : ModulusZone.Value) (i : Nat) :
    CompiledBernsteinWindow.controls a b (CompactEagerFTC.compact (RawRowScale2115.scale g G p)) i =
      g*CompiledBernsteinWindow.controls a b (CompactEagerFTC.compact p) i := by
  change controls _ _ _ (RawExactDegree.compact (NormalizeStock2020.normalize (RawRowScale2115.scale g G p)).num) i = _
  rw [normalize_num_scale,compactScale g (Int.ne_of_gt G)]
  exact affine_scale _ _ _ g (RawExactDegree.compact (NormalizeStock2020.normalize p).num) i

#print axioms compact_controls
#print axioms compact_controls_positive
#print axioms left_scale
#print axioms right_scale
#print axioms reverse_scale
#print axioms compiled_scale
end CoefficientPole.BernsteinHomogeneous2120
