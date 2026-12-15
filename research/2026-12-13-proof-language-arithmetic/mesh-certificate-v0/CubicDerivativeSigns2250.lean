import DirectMonotoneCell2245
import ConstantRootPanel2240
set_option autoImplicit false
namespace CoefficientPole.CubicDerivativeSigns2250
open ModulusZone (Value)
open MasonGuardRational (read)
open BernsteinRawQuadratic (row)
open RawQuadraticVertex2210 (vertex)
open DirectMonotoneCell2245 (Monotone Inc Dec weakInc weakDec)
open WindowSlope (le)
open CutAudit (lt)
open PoleFixture (In)

def sites (l q : Int) (a b : Value) : List Value :=
  letI : DecidablePred (In a b) := fun _ => by unfold In le; infer_instance
  a::b::(if Q : q=0 then [] else if In a b (vertex l q Q) then [vertex l q Q] else [])

theorem endpoints (l q : Int) (a b : Value) : a∈sites l q a b ∧ b∈sites l q a b := by
  unfold sites
  exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem vertex_mem (l q : Int) (a b : Value) (Q : q≠0) (I : In a b (vertex l q Q)) :
    vertex l q Q ∈ sites l q a b := by
  unfold sites
  rw [dif_neg Q,if_pos I]
  simp

theorem site_in (l q : Int) (a b : Value) (O : le a b) :
    ∀ x ∈ sites l q a b, In a b x := by
  intro x Y
  unfold sites at Y
  rcases List.mem_cons.mp Y with rfl|Y
  · exact ⟨Int.le_refl _,O⟩
  rcases List.mem_cons.mp Y with rfl|Y
  · exact ⟨O,Int.le_refl _⟩
  split at Y
  · exact False.elim (List.not_mem_nil Y)
  · split at Y
    next H => exact List.eq_of_mem_singleton Y ▸ H
    next => exact False.elim (List.not_mem_nil Y)

private theorem extremes (p : MasonGeneralRationalABC.Row) (l q : Int) (a b s t x : Value)
    (H : Monotone p s t) (X : In s t x) (S : s∈sites l q a b) (T : t∈sites l q a b) :
    ∃ u v, u∈sites l q a b ∧ v∈sites l q a b ∧ le (read p u) (read p x) ∧ le (read p x) (read p v) := by
  have O := BernsteinDyadicCenter2155.trans X.1 X.2
  have A : In s t s := ⟨Int.le_refl _,O⟩
  have B : In s t t := ⟨O,Int.le_refl _⟩
  rcases H with H|H
  · exact ⟨s,t,S,T,weakInc p H A X X.1,weakInc p H X B X.2⟩
  · exact ⟨t,s,T,S,weakDec p H X B X.2,weakDec p H A X X.1⟩

private theorem strict_affine (c l z : Int) (Z : 0<z) (L : 0<l) (a b : Value) :
    Inc (row c l 0 z Z) a b := by
  intro x y X Y O
  have S := Int.mul_pos x.pos y.pos
  have T : RelationalTail.Sep (x.d*y.d) x y := by
    have D := (SignedOrderCore.gap _ _).mp O
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left (show (1:Int)≤y.v*x.d-x.v*y.d from D)
      (Int.le_of_lt S)
  have B (w : Value) : w.d≤1*(l*w.d+2*0*w.v) := by
    simp only [Int.one_mul,Int.mul_zero,Int.zero_mul,Int.add_zero]
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right
      (show (1:Int)≤l from L) (Int.le_of_lt w.pos)
  exact RelationalTail.pos (Int.mul_pos (Int.mul_pos S (by decide : (0:Int)<1)) Z)
    (QuadraticSlope2225.rational c l 0 z Z a b x y (by decide : (0:Int)<1) S
      (B a) (B b) X.1 Y.2 (Int.le_of_lt O) T)

private theorem decreasing_affine (c l z : Int) (Z : 0<z) (L : l<0) (a b : Value) :
    Dec (row c l 0 z Z) a b := by
  intro x y X Y O
  have S := Int.mul_pos x.pos y.pos
  have T : RelationalTail.Sep (x.d*y.d) x y := by
    have D := (SignedOrderCore.gap _ _).mp O
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left (show (1:Int)≤y.v*x.d-x.v*y.d from D)
      (Int.le_of_lt S)
  have B (w : Value) : w.d≤1*(-(l*w.d+2*0*w.v)) := by
    simp only [Int.one_mul,Int.mul_zero,Int.zero_mul,Int.add_zero,←Int.neg_mul]
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right
      (show (1:Int)≤ -l by omega) (Int.le_of_lt w.pos)
  exact RelationalTail.pos (Int.mul_pos (Int.mul_pos S (by decide : (0:Int)<1)) Z)
    (QuadraticSlope2225.descending c l 0 z Z a b x y (by decide : (0:Int)<1) S
      (B a) (B b) X.1 Y.2 (Int.le_of_lt O) T)

private theorem constant_cmp (c z : Int) (Z : 0<z) (x y : Value) :
    le (read (row c 0 0 z Z) x) (read (row c 0 0 z Z) y) := by
  let p := row c 0 0 z Z
  change le (read p x) (read p y)
  by_cases C : c=0
  · subst c
    have T : ListDegree.lastDegree p.num=none := by change ListDegree.lastDegree [0,0,0]=none; decide
    have X := ConstantRootPanel2240.allReadsZero p T x
    have Y := ConstantRootPanel2240.allReadsZero p T y
    unfold le
    rw [X,Y,Int.zero_mul,Int.zero_mul]
    exact Int.le_refl _
  · have T : ListDegree.lastDegree p.num=some 0 := by
      change ListDegree.lastDegree [c,0,0]=some 0
      simp [ListDegree.lastDegree,C]
    have E := AdjacentSplice.same_trans (RawConstantFast2205.alias p T x) (RawConstantFast2205.alias p T y).symm
    change (read p x).v * (read p y).d ≤ (read p y).v * (read p x).d
    rw [E]
    exact Int.le_refl _

/-- For every rational query, certified sites bracket its quadratic value.
    Neither the sample support nor the queries need share a denominator. -/
theorem range (c l q z : Int) (Z : 0<z) (a b x : Value) (X : In a b x) :
    let p := row c l q z Z
    ∃ u v, u∈sites l q a b ∧ v∈sites l q a b ∧ le (read p u) (read p x) ∧ le (read p x) (read p v) := by
  let p := row c l q z Z
  change ∃ u v, u∈sites l q a b ∧ v∈sites l q a b ∧ le (read p u) (read p x) ∧ le (read p x) (read p v)
  have E := endpoints l q a b
  by_cases Q : q=0
  · subst q
    rcases Int.lt_trichotomy l 0 with N|Y|P
    · exact extremes p l 0 a b a b x (.inr (decreasing_affine c l z Z N a b)) X E.1 E.2
    · subst l
      exact ⟨a,a,E.1,E.1,constant_cmp c z Z a x,constant_cmp c z Z x a⟩
    · exact extremes p l 0 a b a b x (.inl (strict_affine c l z Z P a b)) X E.1 E.2
  let v := vertex l q Q
  by_cases V : le b v
  · exact extremes p l q a b a b x (DirectMonotoneCell2245.left c l q z Z Q a b V) X E.1 E.2
  by_cases W : le v a
  · exact extremes p l q a b a b x (DirectMonotoneCell2245.right c l q z Z Q a b W) X E.1 E.2
  have A : le a v := Int.le_of_lt (Int.lt_of_not_ge W)
  have B : le v b := Int.le_of_lt (Int.lt_of_not_ge V)
  have M := vertex_mem l q a b Q ⟨A,B⟩
  rcases Int.le_total (x.v*v.d) (v.v*x.d) with U|U
  · exact extremes p l q a b a v x (DirectMonotoneCell2245.left c l q z Z Q a v (Int.le_refl _)) ⟨X.1,U⟩ E.1 M
  · exact extremes p l q a b v b x (DirectMonotoneCell2245.right c l q z Z Q v b (Int.le_refl _)) ⟨U,X.2⟩ M E.2

/-- Cubic coefficients are constant, linear, quadratic, cubic. This is
    the exact formal derivative row. The constant coefficient vanishes. -/
def derivative (l q c z : Int) (Z : 0<z) := row l (2*q) (3*c) z Z

def check (l q c z : Int) (Z : 0<z) (a b : Value) (nonnegative : Bool) : Bool :=
  (sites (2*q) (3*c) a b).all (fun x =>
    if nonnegative then decide (0≤(read (derivative l q c z Z) x).v)
    else decide ((read (derivative l q c z Z) x).v≤0))

theorem checkExact (l q c z : Int) (Z : 0<z) (a b : Value) (O : le a b) (s : Bool) :
    check l q c z Z a b s=true ↔
      ∀ x, In a b x → if s then 0≤(read (derivative l q c z Z) x).v
      else (read (derivative l q c z Z) x).v≤0 := by
  let p := derivative l q c z Z
  constructor
  · intro H x X
    obtain ⟨u,v,U,V,L,R⟩ := range l (2*q) (3*c) z Z a b x X
    change le (read p u) (read p x) at L
    change le (read p x) (read p v) at R
    cases s
    · have J : (read p v).v≤0 := of_decide_eq_true (List.all_eq_true.mp H _ V)
      apply Int.le_of_mul_le_mul_right _ (read p v).pos
      exact Int.le_trans R (by simpa only [Int.zero_mul] using
        Int.mul_nonpos_of_nonpos_of_nonneg J (Int.le_of_lt (read p x).pos))
    · have J : 0≤(read p u).v := of_decide_eq_true (List.all_eq_true.mp H _ U)
      apply Int.le_of_mul_le_mul_right _ (read p u).pos
      have N := Int.mul_nonneg J (Int.le_of_lt (read p x).pos)
      exact Int.le_trans (by simpa only [Int.zero_mul] using N) L
  · intro H
    apply List.all_eq_true.mpr
    intro x X
    have S := H x (site_in _ _ _ _ O x X)
    cases s <;> exact decide_eq_true S

/-- Exact finite certification of an arbitrary rational derivative bound,
    with the polarity selecting lower versus upper. -/
def checkBound (l q c z : Int) (Z : 0<z) (a b h : Value) (lower : Bool) : Bool :=
  (sites (2*q) (3*c) a b).all (fun x =>
    if lower then decide (h.v*(read (derivative l q c z Z) x).d ≤
      (read (derivative l q c z Z) x).v*h.d)
    else decide ((read (derivative l q c z Z) x).v*h.d ≤
      h.v*(read (derivative l q c z Z) x).d))

theorem checkBoundExact (l q c z : Int) (Z : 0<z) (a b h : Value) (O : le a b) (s : Bool) :
    checkBound l q c z Z a b h s=true ↔
      ∀ x, In a b x → if s then le h (read (derivative l q c z Z) x)
      else le (read (derivative l q c z Z) x) h := by
  let p := derivative l q c z Z
  constructor
  · intro H x X
    obtain ⟨u,v,U,V,L,R⟩ := range l (2*q) (3*c) z Z a b x X
    cases s
    · exact BernsteinDyadicCenter2155.trans R (show le (read p v) h from
        of_decide_eq_true (List.all_eq_true.mp H _ V))
    · exact BernsteinDyadicCenter2155.trans (show le h (read p u) from
        of_decide_eq_true (List.all_eq_true.mp H _ U)) L
  · intro H
    apply List.all_eq_true.mpr
    intro x X
    have S := H x (site_in _ _ _ _ O x X)
    cases s <;> exact decide_eq_true S

open MovingWindow (atom)
theorem fixtures :
    (check 3 (-12) 8 3 (by decide) (atom 0) (atom 1) true=false) ∧
    (check 3 (-6) 4 1 (by decide) (atom 0) (atom 1) true=true) ∧
    (checkBound 3 (-6) 4 1 (by decide) (atom 0) (atom 1) (atom 1) true=false) := by decide

#print axioms checkBoundExact
#print axioms fixtures
#print axioms range
#print axioms checkExact
end CoefficientPole.CubicDerivativeSigns2250
