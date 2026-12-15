import MasonGroupedFullSplit1230
set_option autoImplicit false
namespace CoefficientPole.FullSplitExactOrders
open IntegerSynthetic IntegerCenter FullSyntheticInventory SplitOwnerReceipts
open IntegerVanishing (ExactOrder product_nonzero)
open IntegerHost (rules)
open CenteredRootSurvival (split_order)
open ListDegree (coefficients)

private theorem addChain (a b p : List Int) :
    rebuildChain (a++b) p=rebuildChain a (rebuildChain b p) := by
  induction a with
  | nil => rfl
  | cons r a ih => exact congrArg (rebuild r 0) ih

private theorem one_shift (s : Int) (p : List Int) (n : Nat)
    (h : ExactOrder (centered s p) n) :
    ExactOrder (centered s (rebuild s 0 p)) (n+1) := by
  unfold centered at *
  rw [same_root]
  refine ⟨?_,h.2⟩
  intro k e
  cases k with
  | zero => rfl
  | succ k => exact h.1 k (Nat.lt_of_succ_lt_succ e)

private theorem repeat_shift (r : Int) (p : List Int) (n : Nat)
    (h : ExactOrder (centered r p) 0) :
    ExactOrder (centered r (rebuildChain (List.replicate n r) p)) n := by
  induction n with
  | zero => exact h
  | succ n ih => exact one_shift r _ n ih

private theorem repeat_away (r s : Int) (p : List Int) (n m : Nat) (away : s≠r)
    (h : ExactOrder (centered s p) m) :
    ExactOrder (centered s (rebuildChain (List.replicate n r) p)) m := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let q := rebuildChain (List.replicate n r) p
    have root : eval r (rebuild r 0 q)=0 := by rw [remainder,divide_rebuild]
    have e := split_order r s (rebuild r 0 q) root away m
    rw [divide_rebuild] at e
    exact e.mpr ih

private theorem rebuilt_terminal_live (rs : List RootSpec) {k : Int} (nz : k≠0) :
    ∀ s, eval s (quotientRow (roster (expand rs)) (rebuildChain (roster (expand rs)) [k]))≠0 :=
  terminal_constant _ rs k (rebuild_chain_terminal _ _) nz

theorem rebuilt_orders (rs : List RootSpec) (k : Int) (nz : k≠0)
    (distinct : rs.Pairwise (fun s t=>s.1≠t.1))
    (z : RootSpec) (mem : z∈rs) :
    ExactOrder (centered z.1 (rebuildChain (roster (expand rs)) [k])) (z.2+1) := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons t rs ih =>
    obtain ⟨apart,d⟩ := List.pairwise_cons.mp distinct
    change ExactOrder (centered z.1 (rebuildChain (List.replicate (t.2+1) t.1 ++ roster (expand rs)) [k])) (z.2+1)
    rw [addChain]
    cases mem with
    | head =>
      let R := roster (expand rs)
      have hn := outside (rebuildChain R [k]) rs (rebuild_chain R [k])
        (rebuilt_terminal_live rs nz) z.1 apart
      have base : ExactOrder (centered z.1 (rebuildChain R [k])) 0 :=
        ⟨fun i e=>False.elim (Nat.not_lt_zero _ e),fun no=>hn ((center_head _ _).symm.trans no)⟩
      exact repeat_shift z.1 _ (z.2+1) base
    | tail _ mem =>
      exact repeat_away t.1 z.1 _ (t.2+1) (z.2+1) (fun e=>apart z mem e.symm) (ih d mem)

theorem exact_orders {rs : List RootSpec} {p : List Int} (full : Full rs p)
    (distinct : rs.Pairwise (fun s t=>s.1≠t.1))
    (z : RootSpec) (mem : z∈rs) : ExactOrder (centered z.1 p) (z.2+1) := by
  obtain ⟨k,e,nz⟩ := full.terminal
  have live : quotientRow (roster (bump rs)) p ≠ [] := fun z=>List.noConfusion (e.symm.trans z)
  have recon := reconstruct_terminal full.chain live
  rw [e] at recon
  exact recon ▸ rebuilt_orders rs k nz distinct z mem

#print axioms rebuilt_orders
#print axioms exact_orders
private theorem has_site (rs : List RootSpec) (h : rs ≠ []) : ∃ x,x∈rs := by
  cases rs with
  | nil => exact False.elim (h rfl)
  | cons z rs => exact ⟨z,List.mem_cons_self ..⟩

private theorem positive_degree (rs : List RootSpec) (h : rs ≠ []) :
    ∃ i, weight rs+rs.length=i+1 := by
  cases rs with
  | nil => exact False.elim (h rfl)
  | cons z rs => exact ⟨z.2+weight rs+rs.length,rfl⟩

private theorem member_left {x : RootSpec} (a b : List RootSpec) (h : x∈a) : x∈a++b := by
  induction h with
  | head => exact List.Mem.head _
  | tail y _ ih => exact List.Mem.tail y ih

/-- From three exact complete integer splits, their addition relation, and
    separate nonconstant summands, derive the split-root Mason degree
    inequality. No degree or local-root-order evidence is supplied. -/
theorem split_abc (a b c : List Int) (ra rb rc : List RootSpec)
    (pa : Full ra a) (pb : Full rb b) (pc : Full rc c)
    (na : ra≠[]) (nb : rb≠[])
    (rel : ∀ i,coefficients c i=coefficients a i+coefficients b i)
    (distinct : (ra++rb++rc).Pairwise (fun r s=>r.1≠s.1)) :
    let d := weight rc+rc.length
    IntegerDegree.Degree (coefficients c) d ∧ d < (ra++rb++rc).length := by
  obtain ⟨i,hi⟩ := positive_degree ra na
  obtain ⟨j,hj⟩ := positive_degree rb nb
  have ab := List.Pairwise.sublist (List.sublist_append_left (ra++rb) rc) distinct
  have da := List.Pairwise.sublist (List.sublist_append_left ra rb) ab
  have db := List.Pairwise.sublist (List.sublist_append_right ra rb) ab
  have dc := List.Pairwise.sublist (List.sublist_append_right (ra++rb) rc) distinct
  have aa := hi ▸ full_degree pa
  have bb := hj ▸ full_degree pb
  obtain ⟨s,hs⟩ := has_site ra na
  have hs' := member_left (ra++rb) rc (member_left ra rb hs)
  exact ⟨full_degree pc,GroupedFullSplitBound.bound a b c ra rb rc i j _
    aa bb (full_degree pc) rel distinct pa pb pc (exact_orders pa da)
    (exact_orders pb db) (exact_orders pc dc) hs'⟩

/-- (x-1)^2 + 4x = (x+1)^2 attains the sharp 2 < 3 bound. -/
theorem sharp_fixture : IntegerDegree.Degree (coefficients [1,2,1]) 2 ∧ 2<3 := by
  have a : Full [(1,1)] [1,-2,1] :=
    ⟨.step rfl (.step rfl (.empty [1])),⟨1,rfl,by decide⟩⟩
  have b : Full [(0,0)] [0,4] := ⟨.step rfl (.empty [4]),⟨4,rfl,by decide⟩⟩
  have c : Full [(-1,1)] [1,2,1] :=
    ⟨.step rfl (.step rfl (.empty [1])),⟨1,rfl,by decide⟩⟩
  have rel (i : Nat) : coefficients [1,2,1] i=coefficients [1,-2,1] i+coefficients [0,4] i := by
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i <;> rfl
  have d : ([(1,1),(0,0),(-1,1)] : List RootSpec).Pairwise (fun r s=>r.1≠s.1) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro u e
      cases e with
      | head => decide
      | tail _ e =>
        cases e with
        | head => decide
        | tail _ e => exact False.elim (List.not_mem_nil e)
    · apply List.pairwise_cons.mpr
      refine ⟨?_,.cons (fun _ e => False.elim (List.not_mem_nil e)) .nil⟩
      intro u e
      cases e with
      | head => decide
      | tail _ e => exact False.elim (List.not_mem_nil e)
  exact split_abc _ _ _ _ _ _ a b c (fun e=>List.noConfusion e) (fun e=>List.noConfusion e) rel d

#print axioms sharp_fixture
#print axioms split_abc
end CoefficientPole.FullSplitExactOrders
