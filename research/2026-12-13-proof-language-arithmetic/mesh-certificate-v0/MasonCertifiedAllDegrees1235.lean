import MasonFullSplitOrders1235
import MasonSplitDegreeSelection
set_option autoImplicit false
namespace CoefficientPole.CertifiedSplitMason
open IntegerSynthetic FullSyntheticInventory SplitOwnerReceipts FullSplitExactOrders
open ListDegree (coefficients)
private theorem pairCross (p q : List RootSpec)
    (h : (p++q).Pairwise (fun u v=>u.1≠v.1))
    {u v : RootSpec} (a : u∈p) (b : v∈q) : u.1≠v.1 := by
  induction p with
  | nil => exact False.elim (List.not_mem_nil a)
  | cons x p ih =>
    obtain ⟨l,r⟩ := List.pairwise_cons.mp h
    cases a with
    | head => exact l v ((List.sublist_append_right p q).subset b)
    | tail _ e => exact ih r e

private theorem append_split {x : RootSpec} (p q : List RootSpec) (h : x∈p++q) : x∈p ∨ x∈q := by
  induction p with
  | nil => exact .inr h
  | cons a p ih =>
    change x∈a::(p++q) at h
    cases h with
    | head => exact .inl (List.Mem.head _)
    | tail _ h => exact (ih h).elim (fun t=>Or.inl (List.Mem.tail a t)) Or.inr

theorem all_degrees (a b c : List Int) (ra rb rc : List RootSpec)
    (fa : Full ra a) (fb : Full rb b) (fc : Full rc c)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (distinct : (ra++rb++rc).Pairwise (fun u v=>u.1≠v.1))
    {site : RootSpec} (present : site∈ra++rb++rc)
    (pa : 0<(weight rb+rb.length)+(weight rc+rc.length))
    (pb : 0<(weight ra+ra.length)+(weight rc+rc.length))
    (pc : 0<(weight ra+ra.length)+(weight rb+rb.length)) :
    weight ra+ra.length<(ra++rb++rc).length ∧
    weight rb+rb.length<(ra++rb++rc).length ∧
    weight rc+rc.length<(ra++rb++rc).length := by
  have hab := List.Pairwise.sublist (List.sublist_append_left (ra++rb) rc) distinct
  have da := List.Pairwise.sublist (List.sublist_append_left ra rb) hab
  have db := List.Pairwise.sublist (List.sublist_append_right ra rb) hab
  have dc := List.Pairwise.sublist (List.sublist_append_right (ra++rb) rc) distinct
  have ab (u : RootSpec) (hu : u∈ra) (v : RootSpec) (hv : v∈rb) :=
    pairCross ra rb hab hu hv
  have cb (u : RootSpec) (hu : u∈rc) (v : RootSpec) (hv : v∈rb) : u.1≠v.1 :=
    fun e=>pairCross (ra++rb) rc distinct ((List.sublist_append_right ra rb).subset hv) hu e.symm
  obtain ⟨k,eq,nz⟩ := fa.terminal
  obtain ⟨l,eq',nz'⟩ := fb.terminal
  apply SplitDegreeSelection.three_degrees a b c ra rb rc fa fb fc rel distinct _ present pa pb pc
  intro z h
  apply grouped_owners a b c ra rb rc fa.chain fb.chain
    (terminal_constant a ra k eq nz) (terminal_constant b rb l eq' nz')
    (exact_orders fa da) (exact_orders fb db) (exact_orders fc dc) ab cb
  exact (append_split (ra++rb) rc h).elim
    (fun e=>(append_split ra rb e).elim Or.inl (fun e=>Or.inr (Or.inl e))) (fun e=>Or.inr (Or.inr e))

private theorem degree_zero_from_bound (p : List Int) (n : Nat)
    (h : IntegerDegree.Degree (coefficients p) n)
    (b : IntegerDegree.Bound (coefficients p) 0) : n=0 := by
  cases n with
  | zero => rfl
  | succ n => exact False.elim (h.2 (b _ (Nat.zero_lt_succ _)))

private theorem zero_inventory (rs : List RootSpec) (z : weight rs+rs.length=0) : rs=[] := by
  cases rs with
  | nil => rfl
  | cons h rs => exact False.elim (Nat.noConfusion z)

private theorem both_zero {i j : Nat} (e : i+j=0) : i=0 ∧ j=0 := by
  cases j with
  | zero => exact ⟨e,rfl⟩
  | succ j => exact False.elim (Nat.noConfusion e)

/-- A nonempty split inventory already guarantees every opposite pair has
    positive degree sum: two constants in an additive triple force the third
    to be constant. Thus no separately supplied degree positivity is needed. -/
theorem all_degrees_from_full (a b c : List Int) (ra rb rc : List RootSpec)
    (fa : Full ra a) (fb : Full rb b) (fc : Full rc c)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (distinct : (ra++rb++rc).Pairwise (fun u v=>u.1≠v.1))
    {site : RootSpec} (present : site∈ra++rb++rc) :
    weight ra+ra.length<(ra++rb++rc).length ∧
    weight rb+rb.length<(ra++rb++rc).length ∧
    weight rc+rc.length<(ra++rb++rc).length := by
  let i := weight ra+ra.length
  let j := weight rb+rb.length
  let d := weight rc+rc.length
  have impossible (ai : i=0) (bj : j=0) (cd : d=0) : False := by
    have aa := zero_inventory ra ai
    have bb := zero_inventory rb bj
    have cc := zero_inventory rc cd
    rw [aa,bb,cc] at present
    exact List.not_mem_nil present
  have az := full_degree fa
  have bz := full_degree fb
  have cz := full_degree fc
  apply all_degrees a b c ra rb rc fa fb fc rel distinct present
  · apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨bj,cd⟩ := both_zero h
    have n (k : Nat) (hk : 0<k) : coefficients a k=0 := by
      have b := (bj ▸ bz).1 k hk
      have c := (cd ▸ cz).1 k hk
      have e := rel k
      rw [b,c,Int.add_zero] at e
      exact e.symm
    exact impossible (degree_zero_from_bound a i az n) bj cd
  · apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨ai,cd⟩ := both_zero h
    have n (k : Nat) (hk : 0<k) : coefficients b k=0 := by
      have a := (ai ▸ az).1 k hk
      have c := (cd ▸ cz).1 k hk
      have e := rel k
      rw [a,c,PairArithmetic.comm 0,Int.add_zero] at e
      exact e.symm
    exact impossible ai (degree_zero_from_bound b j bz n) cd
  · apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨ai,bj⟩ := both_zero h
    have n (k : Nat) (hk : 0<k) : coefficients c k=0 := by
      have a := (ai ▸ az).1 k hk
      have b := (bj ▸ bz).1 k hk
      exact (rel k).trans (by rw [a,b,Int.add_zero])
    exact impossible ai bj (degree_zero_from_bound c d cz n)

#print axioms all_degrees_from_full
#print axioms all_degrees
end CoefficientPole.CertifiedSplitMason
