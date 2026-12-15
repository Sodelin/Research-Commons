import IntegerRootChainRebuild1200
set_option autoImplicit false
namespace CoefficientPole.IntegerSynthetic

abbrev RootSpec := Int × Nat

def roster : List RootSpec → List Int
  | [] => []
  | (r,k)::rs => List.replicate k r ++ roster rs

def weight : List RootSpec → Nat
  | [] => 0
  | x::xs => x.2 + weight xs

private theorem tagged {r : Int} {k : Nat} {x : Int} (h : x ∈ List.replicate k r) :
    x = r := by
  induction k with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ k ih =>
    change x ∈ r::List.replicate k r at h
    cases h with
    | head => rfl
    | tail _ e => exact ih e

private theorem appendSplit {x : Int} (a b : List Int) (h : x∈a++b) : x∈a ∨ x∈b := by
  induction a with
  | nil => exact .inr h
  | cons y t ih =>
    change x∈y::(t++b) at h
    cases h with
    | head => exact .inl (List.Mem.head t)
    | tail _ e => exact (ih e).elim (fun f=>Or.inl (List.Mem.tail y f)) Or.inr

private theorem rosterOrigin {x : Int} (rs : List RootSpec) (h : x ∈ roster rs) :
    ∃ spec, spec ∈ rs ∧ x=spec.1 := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons spec tail ih =>
    change x∈List.replicate spec.2 spec.1++roster tail at h
    cases appendSplit _ _ h with
    | inl e => exact ⟨spec, List.mem_cons_self .., tagged e⟩
    | inr e =>
      obtain ⟨k,hk,z⟩ := ih e
      exact ⟨k,List.mem_cons_of_mem _ hk,z⟩

private theorem concatLen (a b : List Int) :
    (a++b).length=a.length+b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons a t ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private theorem repeatLen (r : Int) (n : Nat) :
    (List.replicate n r).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem roster_weight (rs : List RootSpec) : (roster rs).length=weight rs := by
  induction rs with
  | nil => rfl
  | cons s t ih =>
    change (List.replicate s.2 s.1 ++ roster t).length=s.2+weight t
    rw [concatLen,repeatLen,ih]

/-- Independently checked multiplicity receipts at pairwise distinct centers
    give a single joint receipt for an arbitrary finite root inventory. -/
theorem joint_roster (rs : List RootSpec) (p : List Int)
    (distinct : rs.Pairwise (fun a b=>a.1≠b.1))
    (each : ∀ s, s ∈ rs → RootChain (List.replicate s.2 s.1) p) :
    RootChain (roster rs) p := by
  induction rs with
  | nil => exact .empty p
  | cons s t ih =>
    obtain ⟨fresh,d⟩ := List.pairwise_cons.mp distinct
    apply chain_merge (each s (List.mem_cons_self ..)) (ih d (fun x hx=>each x (List.mem_cons_of_mem _ hx)))
    intro r hr y hy eq
    obtain ⟨x,hx,hyx⟩ := rosterOrigin t hy
    exact fresh x hx ((tagged hr).symm.trans (eq.symm.trans hyx))

theorem joint_degree (rs : List RootSpec) (p : List Int) (d : Nat)
    (cap : IntegerDegree.Bound (ListDegree.coefficients p) d)
    (distinct : rs.Pairwise (fun a b=>a.1≠b.1))
    (each : ∀ s, s ∈ rs → checkChain (List.replicate s.2 s.1) (p.take (d+1)) = true)
    {x : Int} (nz : eval x p ≠ 0) : weight rs ≤ d := by
  have j := joint_roster rs (p.take (d+1)) distinct (fun s hs => (checkChain_exact _ _).mp (each s hs))
  exact roster_weight rs ▸ chain_budget cap j nz

theorem joint_factor (rs : List RootSpec) (p : List Int)
    (distinct : rs.Pairwise (fun a b=>a.1≠b.1))
    (each : ∀ s, s∈rs → checkChain (List.replicate s.2 s.1) p = true)
    (x : Int) :
    eval x p = linearPack x (roster rs)*eval x (quotientRow (roster rs) p) :=
  chain_factor (joint_roster rs p distinct (fun s h=>(checkChain_exact _ _).mp (each s h))) x

#print axioms roster_weight
#print axioms joint_roster
#print axioms joint_degree
#print axioms joint_factor
private theorem through (x : Int) (a b : List Int) :
    (x::(a++b)).Perm (a++(x::b)) := by
  induction a with
  | nil => exact List.Perm.refl _
  | cons y t ih => exact (List.Perm.swap y x (t++b)).trans (List.Perm.cons y ih)

private theorem appendZero (a : List Int) : a ++ [] = a := by
  induction a with
  | nil => rfl
  | cons x t ih => exact congrArg (List.cons x) ih

private theorem appendSwap (a b : List Int) : (a++b).Perm (b++a) := by
  induction a with
  | nil =>
    rw [appendZero]
    exact List.Perm.refl _
  | cons x t ih => exact (List.Perm.cons x ih).trans (through x b t)

private theorem chainPrefix (a b p : List Int) (h : RootChain (a++b) p) : RootChain a p := by
  induction a generalizing p with
  | nil => exact .empty p
  | cons r rs ih =>
    change RootChain (r::(rs++b)) p at h
    cases h with
    | step root tail => exact .step root (ih _ tail)

theorem independent_rosters (rs : List RootSpec) (p : List Int) {x : Int}
    (nz : eval x p ≠ 0) (h : RootChain (roster rs) p) :
    ∀ s, s∈rs → RootChain (List.replicate s.2 s.1) p := by
  induction rs with
  | nil => intro s e; exact False.elim (List.not_mem_nil e)
  | cons u us ih =>
    intro s e
    change RootChain (List.replicate u.2 u.1 ++ roster us) p at h
    cases e with
    | head => exact chainPrefix _ _ p h
    | tail _ es =>
      have hp := (chain_perm (appendSwap (List.replicate u.2 u.1) (roster us)) h nz).1
      exact ih (chainPrefix _ _ p hp) s es

theorem joint_check_iff (rs : List RootSpec) (p : List Int) {x : Int}
    (nz : eval x p ≠ 0) (d : rs.Pairwise (fun a b=>a.1≠b.1)) :
    checkChain (roster rs) p = true ↔
      ∀ s, s∈rs → checkChain (List.replicate s.2 s.1) p = true :=
  ⟨fun j s h => (checkChain_exact _ _).mpr
    (independent_rosters rs p nz ((checkChain_exact _ _).mp j) s h),
    fun h => (checkChain_exact _ _).mpr (joint_roster rs p d
      (fun s hs=>(checkChain_exact _ _).mp (h s hs)))⟩

#print axioms independent_rosters
#print axioms joint_check_iff
/-- The precise reason to prohibit duplicate centers in a joint inventory:
    the same one-factor proof can be asserted twice without another factor. -/
theorem overlap_fixture :
    checkChain [1] [-1,1] = true ∧
    checkChain (roster [(1,1),(1,1)]) [-1,1] = false :=
  ⟨rfl,rfl⟩

theorem disjoint_fixture :
    checkChain (roster [(1,2),(2,2)]) [4,-12,13,-6,1] = true ∧
    quotientRow (roster [(1,2),(2,2)]) [4,-12,13,-6,1] = [1] :=
  ⟨rfl,rfl⟩

#print axioms overlap_fixture
#print axioms disjoint_fixture
end CoefficientPole.IntegerSynthetic
