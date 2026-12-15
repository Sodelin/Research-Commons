import MasonIntegerCenter
set_option autoImplicit false
namespace CoefficientPole.CenteredRootSurvival
open IntegerSynthetic IntegerCenter
open IntegerVanishing (ExactOrder headLive exact_order_iff_left coefficient_at product_nonzero vanish_iff)
open IntegerHost (rules)
open ListDegree (coefficients)
open PairArithmetic SignedOrderCore

def atCenter (s : Int) (p : List Int) : Series Int :=
  coefficients (recenter s p)

private theorem constant (r s : Int) : linear (r-s) 0 = s-r := by
  change -(r-s)=s-r
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.neg_neg,comm (-r)]

private theorem gap (r s : Int) (ne : s≠r) : s-r≠0 := by
  intro e
  apply ne
  have f := congrArg (fun t : Int=> t+r) e
  change (s-r)+r=0+r at f
  rw [Int.sub_eq_add_neg,asc,comm (-r) r,inverse,Int.add_zero,comm 0,Int.add_zero] at f
  exact f

private theorem centered_factor (r s : Int) (p : List Int) (hz : eval r p=0)
    (k : Nat) (live : p≠[]) :
    atCenter s p k = mul rules (linear (r-s)) (atCenter s (divide r p).2) k := by
  cases p with
  | nil => exact False.elim (live rfl)
  | cons a t =>
    have h : rebuild r 0 (divide r (a::t)).2 = a::t := by
      rw [←hz,remainder]
      exact rebuild_divide _ _ _
    exact (congrArg (fun q => atCenter s q k) h).symm.trans
      (centered_mul s r (divide r (a::t)).2 k)

theorem split_order (r s : Int) (p : List Int) (hz : eval r p=0)
    (ne : s≠r) (n : Nat) : ExactOrder (atCenter s p) n ↔
      ExactOrder (atCenter s (divide r p).2) n := by
  cases p with
  | nil => exact Iff.rfl
  | cons a t =>
    have nz : (a::t : List Int) ≠ [] := fun e=>List.noConfusion e
    have e := fun k=>centered_factor r s (a::t) hz k nz
    have v : headLive (linear (r-s)) := fun bad => gap r s ne ((constant r s).symm.trans bad)
    have B := exact_order_iff_left (linear (r-s)) (atCenter s (divide r (a::t)).2) v n
    exact ⟨fun b => B.mp ⟨fun k l=>(e k).symm.trans (b.1 k l),fun h=>b.2 ((e n).trans h)⟩,
      fun b=>let t := B.mpr b; ⟨fun k l=>(e k).trans (t.1 k l),fun h=>t.2 ((e n).symm.trans h)⟩⟩

theorem split_leading (r s : Int) (p : List Int) (hz : eval r p=0)
    (n : Nat) (h : Vanish rules (atCenter s (divide r p).2) n) :
    atCenter s p n = (s-r) * atCenter s (divide r p).2 n := by
  cases p with
  | nil =>
    change 0=(s-r)*0
    exact (Int.mul_zero _).symm
  | cons a t =>
    have nz : (a::t : List Int) ≠ [] := fun e=>List.noConfusion e
    have flip : mul rules (linear (r-s)) (atCenter s (divide r (a::t)).2) n =
        mul rules (atCenter s (divide r (a::t)).2) (linear (r-s)) n :=
      IntegerConvolution.commutative _ _ _
    rw [centered_factor r s (a::t) hz n nz,flip,coefficient_at _ _ _ h,constant,timesComm]

/-- Distinct-center preservation lifts from one split to an arbitrary
    verified roster, without requiring the roster itself to be distinct. -/
theorem chain_order {rs p : List Int} (h : RootChain rs p) {s : Int}
    (away : ∀ r, r∈rs → s≠r) (n : Nat) :
      ExactOrder (atCenter s p) n ↔ ExactOrder (atCenter s (quotientRow rs p)) n := by
  induction h with
  | empty => exact Iff.rfl
  | @step r rs p hz tail ih =>
    exact (split_order r s p hz (away r (List.mem_cons_self ..)) n).trans
      (ih (fun r hr=>away r (List.mem_cons_of_mem _ hr)))

theorem chain_leading {rs p : List Int} (h : RootChain rs p) {s : Int}
    (away : ∀ r, r∈rs → s≠r) (n : Nat)
    (b : ExactOrder (atCenter s (quotientRow rs p)) n) :
    atCenter s p n = linearPack s rs * atCenter s (quotientRow rs p) n := by
  induction h with
  | empty => exact (Int.one_mul _).symm
  | @step r rs p hz tail ih =>
    have a : ∀ v, v∈rs → s≠v := fun v hv=>away v (List.mem_cons_of_mem _ hv)
    calc
      atCenter s p n = (s-r)*atCenter s (divide r p).2 n :=
        split_leading r s p hz n (((chain_order tail a n).mpr b).1)
      _ = (s-r)*(linearPack s rs * atCenter s (quotientRow rs (divide r p).2) n) :=
        congrArg ((s-r)*·) (ih a b)
      _ = _ := (slide _ _ _).symm

#print axioms centered_factor
#print axioms split_order
#print axioms split_leading
#print axioms chain_order
#print axioms chain_leading
end CoefficientPole.CenteredRootSurvival
