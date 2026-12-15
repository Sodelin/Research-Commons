import IntegerWeightedRootChain1155
set_option autoImplicit false
namespace CoefficientPole.IntegerSynthetic
open SignedOrderCore PairArithmetic

/-- Given a remainder and any quotient, construct the ascending input row.
    It retains exactly one slot more, including a leading slot if zero. -/
def rebuild (r : Int) : Int → List Int → List Int
  | b, [] => [b]
  | b, q::qs => (b-r*q)::rebuild r q qs

theorem rebuild_slots (r b : Int) (q : List Int) :
    (rebuild r b q).length=q.length+1 := by
  induction q generalizing b with
  | nil => rfl
  | cons v vs ih => exact congrArg Nat.succ (ih v)

private theorem cancel_right (b d : Int) : b-d+d=b := by
  rw [Int.sub_eq_add_neg,asc,comm (-d),inverse,Int.add_zero]

private theorem cancel_left (b d : Int) : b+d-d=b := by
  rw [Int.sub_eq_add_neg,asc,inverse,Int.add_zero]

theorem divide_rebuild (r b : Int) (q : List Int) :
    divide r (rebuild r b q) = (b,q) := by
  induction q generalizing b with
  | nil => rfl
  | cons v vs ih =>
    have go (x : Int) (l : List Int) (positive : l ≠ []) :
        divide r (x::l) = (x + r*(divide r l).1,(divide r l).1::(divide r l).2) := by
      cases l with
      | nil => exact False.elim (positive rfl)
      | cons a t => rfl
    have nz : rebuild r v vs ≠ [] := by
      intro eq
      have h := rebuild_slots r v vs
      rw [eq] at h
      exact Nat.noConfusion h
    change divide r ((b-r*v)::rebuild r v vs) = (b,v::vs)
    rw [go _ _ nz,ih v]
    exact congrArg (fun w => (w,v::vs)) (cancel_right b (r*v))

theorem rebuild_divide (r a : Int) (p : List Int) :
    rebuild r (divide r (a::p)).1 (divide r (a::p)).2 = a::p := by
  induction p generalizing a with
  | nil => rfl
  | cons v vs ih =>
    change ((a+r*(divide r (v::vs)).1)-r*(divide r (v::vs)).1)::
         rebuild r (divide r (v::vs)).1 (divide r (v::vs)).2 = a::v::vs
    rw [cancel_left,ih]

def rebuildChain : List Int → List Int → List Int
  | [], q => q
  | r::rs,q => rebuild r 0 (rebuildChain rs q)

theorem rebuild_chain (rs q : List Int) : RootChain rs (rebuildChain rs q) := by
  induction rs with
  | nil => exact .empty q
  | cons r rs ih =>
    change RootChain (r::rs) (rebuild r 0 (rebuildChain rs q))
    apply RootChain.step
    · exact (remainder r _).trans (congrArg Prod.fst (divide_rebuild r 0 _))
    · rw [divide_rebuild]
      exact ih

theorem rebuild_chain_terminal (rs q : List Int) :
    quotientRow rs (rebuildChain rs q) = q := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change quotientRow rs (divide r (rebuild r 0 (rebuildChain rs q))).2 = q
    rw [divide_rebuild]
    exact ih

#print axioms rebuild_slots
#print axioms divide_rebuild
#print axioms rebuild_divide
#print axioms rebuild_chain
#print axioms rebuild_chain_terminal
private theorem cross_step (a b w z t : Int) :
    (w-b*z)-a*(z-b*t)=(w-a*z)-b*(z-a*t) := by
  have sm (x y z : Int) : x*(y-z)=x*y-x*z := by
    rw [timesComm x (y-z),subTimes,timesComm y x,timesComm z x]
  rw [sm,sm]
  have eq : a*(b*t)=b*(a*t) := switch a b t
  rw [eq]
  simp only [Int.sub_eq_add_neg,flipSum,Int.neg_neg]
  exact (asc w _ _).trans (by
    rw [←asc (-(b*z)) (-(a*z)),comm (-(b*z)),asc (-(a*z)),←asc w])

private theorem cross_tail (a b w z : Int) (q : List Int) :
    rebuild a (w-b*z) (rebuild b z q) =
      rebuild b (w-a*z) (rebuild a z q) := by
  induction q generalizing w z with
  | nil =>
    change [(w-b*z)-a*z,z]=[(w-a*z)-b*z,z]
    have h : (w-b*z)-a*z=(w-a*z)-b*z := by
      simp only [Int.sub_eq_add_neg]
      rw [asc w,comm (-(b*z)),←asc w]
    exact congrArg (fun v => [v,z]) h
  | cons t ts ih =>
    change ((w-b*z)-a*(z-b*t))::rebuild a (z-b*t) (rebuild b t ts)=
      ((w-a*z)-b*(z-a*t))::rebuild b (z-a*t) (rebuild a t ts)
    rw [cross_step,ih z t]

/-- Inserting two exact linear roots commutes coefficient-for-coefficient,
    even with zero columns retained or equal centers. -/
theorem rebuild_swap (a b : Int) (q : List Int) :
    rebuild a 0 (rebuild b 0 q) = rebuild b 0 (rebuild a 0 q) := by
  have h := cross_tail a b 0 0 q
  rw [Int.mul_zero,Int.mul_zero,diag] at h
  exact h

theorem rebuild_perm {rs ss : List Int} (h : rs.Perm ss) (q : List Int) :
    rebuildChain rs q = rebuildChain ss q := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (rebuild a 0) ih
  | swap a b l => exact rebuild_swap _ _ (rebuildChain l q)
  | trans _ _ a b => exact a.trans b

theorem chain_reconstruct {rs p : List Int} (h : RootChain rs p)
    {x : Int} (nz : eval x p ≠ 0) : rebuildChain rs (quotientRow rs p) = p := by
  induction h with
  | empty => rfl
  | @step r rs p root tail ih =>
    have z : eval x (divide r p).2 ≠ 0 := by
      intro h
      apply nz
      rw [factor_exact r p root,h,Int.mul_zero]
    change rebuild r 0 (rebuildChain rs (quotientRow rs (divide r p).2)) = p
    rw [ih z, ←root, remainder]
    cases p with
    | nil => exact False.elim (nz rfl)
    | cons v vs => exact rebuild_divide r v vs

/-- Any permutation of the same exact removal roster works for a nonzero
    input and ends on the identical integer coefficient row. -/
theorem chain_perm {rs ss p : List Int} (perm : rs.Perm ss) (h : RootChain rs p)
    {x : Int} (nz : eval x p ≠ 0) :
    RootChain ss p ∧ quotientRow ss p = quotientRow rs p := by
  have eq := (rebuild_perm perm (quotientRow rs p)).symm.trans (chain_reconstruct h nz)
  refine ⟨eq ▸ rebuild_chain ss _,?_⟩
  exact (congrArg (quotientRow ss) eq).symm.trans (rebuild_chain_terminal ss _)

theorem check_perm {rs ss p : List Int} (perm : rs.Perm ss) {x : Int}
    (nz : eval x p ≠ 0) : checkChain rs p = true ↔ checkChain ss p = true :=
  ⟨fun h => (checkChain_exact ss p).mpr (chain_perm perm ((checkChain_exact rs p).mp h) nz).1,
  fun h => (checkChain_exact rs p).mpr (chain_perm perm.symm ((checkChain_exact ss p).mp h) nz).1⟩

#print axioms rebuild_swap
#print axioms rebuild_perm
#print axioms chain_reconstruct
#print axioms chain_perm
#print axioms check_perm
/-- At two distinct exact roots, removing one leaves the other exact,
    and the two routes give literally the same quotient row. -/
theorem division_diamond (p : List Int) {r s : Int} (rs : s ≠ r)
    (hr : eval r p = 0) (hs : eval s p = 0) :
    eval s (divide r p).2 = 0 ∧ eval r (divide s p).2 = 0 ∧
    (divide s (divide r p).2).2 = (divide r (divide s p).2).2 := by
  refine ⟨(other_root p hr rs).mp hs,(other_root p hs (fun e=>rs e.symm)).mp hr,?_⟩
  cases p with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b bs =>
      let q := (divide s (divide r (a::b::bs)).2).2
      have rr : rebuild r 0 (divide r (a::b::bs)).2 = a::b::bs := by
        rw [← hr, remainder]
        exact rebuild_divide r a _
      have z : eval s (divide r (a::b::bs)).2 = 0 := (other_root _ hr rs).mp hs
      have sub : rebuild s 0 q = (divide r (a::b::bs)).2 := by
        change rebuild s 0 (divide s ((divide r (b::bs)).1::(divide r (b::bs)).2)).2 =
          (divide r (b::bs)).1::(divide r (b::bs)).2
        rw [← z, remainder]
        exact rebuild_divide _ _ _
      have full : rebuild s 0 (rebuild r 0 q) = a::b::bs :=
        (rebuild_swap _ _ q).trans (by rw [sub]; exact rr)
      have step : (divide s (a::b::bs)).2 = rebuild r 0 q := by
        rw [← full,divide_rebuild]
      rw [step,divide_rebuild]

#print axioms division_diamond
theorem chain_survives_split {rs p : List Int} {r : Int}
    (h : RootChain rs p) (root : eval r p=0) (apart : ∀ s, s∈rs → s≠r) :
    RootChain rs (divide r p).2 := by
  induction h with
  | empty => exact .empty _
  | @step s ss p hs tail ih =>
    have facts := division_diamond p (apart s (List.mem_cons_self ..)) root hs
    have t := ih facts.2.1 (fun z hz=>apart z (List.mem_cons_of_mem _ hz))
    exact .step facts.1 (facts.2.2.symm ▸ t)

/-- Independent exact rosters whose centers do not overlap can be merged.
    Each roster is allowed arbitrary repeated centers internally. -/
theorem chain_merge {rs ss p : List Int} (h : RootChain rs p) (g : RootChain ss p)
    (apart : ∀ r, r∈rs → ∀ s, s∈ss → s≠r) :
    RootChain (rs++ss) p := by
  induction h with
  | empty => exact g
  | @step r rr p root tail ih =>
    have t := chain_survives_split g root (apart r (List.mem_cons_self ..))
    exact .step root (ih t (fun z hz s hs=>apart z (List.mem_cons_of_mem _ hz) s hs))

private theorem appendSlots (rs ss : List Int) : (rs++ss).length=rs.length+ss.length := by
  induction rs with
  | nil => exact (Nat.zero_add _).symm
  | cons r rs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem combined_degree {rs ss p : List Int} {d : Nat} {x : Int}
    (cap : IntegerDegree.Bound (ListDegree.coefficients p) d)
    (h : RootChain rs (p.take (d+1))) (g : RootChain ss (p.take (d+1)))
    (apart : ∀ r, r∈rs → ∀ s, s∈ss → s≠r)
    (nz : eval x p ≠ 0) : rs.length+ss.length ≤ d := by
  have b := chain_budget cap (chain_merge h g apart) nz
  exact (appendSlots rs ss) ▸ b

#print axioms chain_survives_split
#print axioms chain_merge
#print axioms combined_degree
end CoefficientPole.IntegerSynthetic
