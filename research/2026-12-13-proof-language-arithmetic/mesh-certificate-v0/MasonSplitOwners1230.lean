import MasonThreeOwnerBudget1225
set_option autoImplicit false
namespace CoefficientPole.SplitOwnerReceipts
open IntegerSynthetic IntegerCenter ThreeOwnerBudget
open IntegerVanishing (ExactOrder product_nonzero)
open PairArithmetic

def expand (rs : List RootSpec) : List RootSpec :=
  rs.map (fun z => (z.1,z.2+1))

private theorem rep_origin (s : Int) (n : Nat) (r : Int) (h : r∈List.replicate n s) : r=s := by
  induction n with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ n ih =>
    change r∈s::List.replicate n s at h
    cases h with
    | head => rfl
    | tail _ e => exact ih e

private theorem append_mem {x : Int} (l r : List Int) (h : x∈l++r) : x∈l ∨ x∈r := by
  induction l with
  | nil => exact .inr h
  | cons a l ih =>
    change x∈a::(l++r) at h
    cases h with
    | head => exact .inl (List.Mem.head l)
    | tail _ e => exact (ih e).elim (fun t=>Or.inl (List.Mem.tail a t)) Or.inr

theorem expanded_origin (rs : List RootSpec) {r : Int} (h : r∈roster (expand rs)) :
    ∃ a, a∈rs ∧ r=a.1 := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a as ih =>
    change r∈List.replicate (a.2+1) a.1 ++ roster (expand as) at h
    cases append_mem _ _ h with
    | inl e => exact ⟨a,List.mem_cons_self ..,rep_origin _ _ _ e⟩
    | inr e =>
      obtain ⟨u,he,hz⟩ := ih e
      exact ⟨u,List.mem_cons_of_mem _ he,hz⟩

private theorem gap_ne (s r : Int) (h : s≠r) : s-r≠0 := by
  intro e
  apply h
  have f := congrArg (fun x : Int=>x+r) e
  change (s-r)+r=0+r at f
  rw [Int.sub_eq_add_neg,asc,comm (-r) r,inverse,Int.add_zero,comm 0,Int.add_zero] at f
  exact f

private theorem pack_live (s : Int) (rs : List Int) (apart : ∀ r,r∈rs → s≠r) : linearPack s rs≠0 := by
  induction rs with
  | nil => intro h; cases h
  | cons r rs ih =>
    exact product_nonzero (gap_ne s r (apart r (List.mem_cons_self ..)))
      (ih (fun z h=>apart z (List.mem_cons_of_mem _ h)))

/-- A checked full split and live terminal constant exclude roots outside its
    roster; there is no independently supplied nonzero evaluation at a site. -/
theorem outside (p : List Int) (rs : List RootSpec)
    (chain : RootChain (roster (expand rs)) p)
    (terminal : ∀ s, eval s (quotientRow (roster (expand rs)) p)≠0)
    (s : Int) (apart : ∀ z,z∈rs → s≠z.1) : eval s p≠0 := by
  have t := pack_live s (roster (expand rs)) (fun r h=>by
    obtain ⟨z,hz,ez⟩ := expanded_origin rs h
    exact ez.symm ▸ apart z hz)
  exact fun z=>product_nonzero t (terminal s) ((chain_factor chain s).symm.trans z)

theorem terminal_constant (p : List Int) (rs : List RootSpec) (k : Int)
    (h : quotientRow (roster (expand rs)) p=[k]) (nz : k≠0) :
    ∀ s, eval s (quotientRow (roster (expand rs)) p)≠0 := by
  intro s e
  rw [h] at e
  change k+s*0=0 at e
  rw [Int.mul_zero,Int.add_zero] at e
  exact nz e

/-- Grouped exact root-order tests and disjoint complete inputs produce all
    three local owner receipts from two live terminal sources. -/
theorem grouped_owners (a b c : List Int) (ra rb rc : List RootSpec)
    (sa : RootChain (roster (expand ra)) a)
    (sb : RootChain (roster (expand rb)) b)
    (ta : ∀ s, eval s (quotientRow (roster (expand ra)) a)≠0)
    (tb : ∀ s, eval s (quotientRow (roster (expand rb)) b)≠0)
    (ea : ∀ z,z∈ra → ExactOrder (centered z.1 a) (z.2+1))
    (eb : ∀ z,z∈rb → ExactOrder (centered z.1 b) (z.2+1))
    (ec : ∀ z,z∈rc → ExactOrder (centered z.1 c) (z.2+1))
    (ab : ∀ u,u∈ra → ∀ v,v∈rb → u.1≠v.1)
    (cb : ∀ u,u∈rc → ∀ v,v∈rb → u.1≠v.1)
    (z : RootSpec) (owner : z∈ra ∨ z∈rb ∨ z∈rc) : Owner a b c z := by
  rcases owner with za | zb | zc
  · exact .left (ea z za) (outside b rb sb tb z.1 (ab z za))
  · exact .right (eb z zb) (outside a ra sa ta z.1 (fun w hw e=>ab w hw z zb e.symm))
  · exact .sum (ec z zc) (outside b rb sb tb z.1 (cb z zc))

#print axioms expanded_origin
#print axioms outside
#print axioms terminal_constant
#print axioms grouped_owners
private theorem member_append {α : Type} {x : α} (p q : List α) (h : x∈p++q) : x∈p ∨ x∈q := by
  induction p with
  | nil => exact .inr h
  | cons a p ih =>
    change x∈a::(p++q) at h
    cases h with
    | head => exact .inl (List.Mem.head p)
    | tail _ h => exact (ih h).elim (fun t=>Or.inl (List.Mem.tail a t)) Or.inr

private theorem weight_append (p q : List RootSpec) :
    weight (p++q)=weight p+weight q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons u p ih =>
    change u.2+weight (p++q)=(u.2+weight p)+weight q
    exact (congrArg (u.2+·) ih).trans (Nat.add_assoc _ _ _).symm

private theorem len_append (p q : List RootSpec) :
    (p++q).length=p.length+q.length := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons a p ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private theorem natShuffle (a b c d : Nat) : a+b+(c+d)=a+c+(b+d) := by
  rw [Nat.add_assoc a b,Nat.add_assoc a c,←Nat.add_assoc b c,Nat.add_comm b c,Nat.add_assoc c b]

theorem expanded_weight (rs : List RootSpec) :
    weight (expand rs)=weight rs+rs.length := by
  induction rs with
  | nil => rfl
  | cons z rs ih =>
    change (z.2+1)+weight (expand rs)=(z.2+weight rs)+(rs.length+1)
    rw [ih,Nat.add_assoc z.2, Nat.add_comm 1 (weight rs+rs.length),
      Nat.add_assoc (weight rs), ←Nat.add_assoc z.2]

theorem total_inventory (ra rb rc : List RootSpec)
    (i j d : Nat)
    (a : weight (expand ra)=i+1) (b : weight (expand rb)=j+1) (c : weight (expand rc)=d) :
    weight (ra++rb++rc)+(ra++rb++rc).length=(i+j+1)+(d+1) := by
  rw [weight_append,weight_append,len_append,len_append]
  calc
    _ = ((weight ra+weight rb)+(ra.length+rb.length))+(weight rc+rc.length) :=
      natShuffle _ _ _ _
    _ = (weight ra+ra.length)+(weight rb+rb.length)+(weight rc+rc.length) :=
      congrArg (fun x : Nat=>x+(weight rc+rc.length)) (natShuffle _ _ _ _)
    _ = (i+1)+(j+1)+d := by
      rw [←expanded_weight,←expanded_weight,←expanded_weight,a,b,c]
    _ = (i+j+1)+(d+1) := by
      rw [natShuffle i 1 j 1,←Nat.add_assoc (i+j) 1 1,Nat.add_assoc (i+j+1),Nat.add_comm 1 d]

private theorem appendInLeft {x : RootSpec} (p q : List RootSpec) (h : x∈p) : x∈p++q := by
  induction h with
  | head => exact List.Mem.head _
  | tail a _ ih => exact List.Mem.tail a ih

private theorem appendInRight (p q : List RootSpec) {x : RootSpec} (h : x∈q) : x∈p++q := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.Mem.tail a ih

private theorem pairLeft (p q : List RootSpec)
    (h : (p++q).Pairwise (fun u v=>u.1≠v.1)) :
    p.Pairwise (fun u v=>u.1≠v.1) := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    obtain ⟨u,w⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun b e=>u b (appendInLeft p q e),ih w⟩

private theorem pairCross (p q : List RootSpec)
    (h : (p++q).Pairwise (fun u v=>u.1≠v.1))
    {u v : RootSpec} (a : u∈p) (b : v∈q) : u.1≠v.1 := by
  induction p with
  | nil => exact False.elim (List.not_mem_nil a)
  | cons x p ih =>
    obtain ⟨l,r⟩ := List.pairwise_cons.mp h
    cases a with
    | head => exact l v (appendInRight p q b)
    | tail _ e => exact ih r e

theorem grouped_bound
    (a b c : List Int) (ra rb rc : List RootSpec) (i j d : Nat)
    (pa : IntegerDegree.Bound (ListDegree.coefficients a) (i+1))
    (pb : IntegerDegree.Bound (ListDegree.coefficients b) (j+1))
    (relation : ∀ k,ListDegree.coefficients c k=ListDegree.coefficients a k+ListDegree.coefficients b k)
    (distinct : (ra++rb++rc).Pairwise (fun u v=>u.1≠v.1))
    (ca : weight (expand ra)=i+1) (cb : weight (expand rb)=j+1) (cc : weight (expand rc)=d)
    (sa : RootChain (roster (expand ra)) a)
    (sb : RootChain (roster (expand rb)) b)
    (ta : ∀ s, eval s (quotientRow (roster (expand ra)) a)≠0)
    (tb : ∀ s, eval s (quotientRow (roster (expand rb)) b)≠0)
    (ea : ∀ z,z∈ra → ExactOrder (centered z.1 a) (z.2+1))
    (eb : ∀ z,z∈rb → ExactOrder (centered z.1 b) (z.2+1))
    (ec : ∀ z,z∈rc → ExactOrder (centered z.1 c) (z.2+1))
    {s : RootSpec} (site : s∈ra++rb++rc) : d < (ra++rb++rc).length := by
  apply complete_inventory_degree a b c (ra++rb++rc) i j d pa pb relation distinct _ site
    (total_inventory ra rb rc i j d ca cb cc)
  intro z e
  have ab (u : RootSpec) (hu : u∈ra) (v : RootSpec) (hv : v∈rb) :
      u.1≠v.1 := pairCross ra rb (pairLeft (ra++rb) rc distinct) hu hv
  have cross (u : RootSpec) (hu : u∈rc) (v : RootSpec) (hv : v∈rb) :
      u.1≠v.1 := fun e=>pairCross (ra++rb) rc distinct (appendInRight ra rb hv) hu e.symm
  apply grouped_owners a b c ra rb rc sa sb ta tb ea eb ec ab cross
  exact (member_append (ra++rb) rc e).elim
    (fun e=> (member_append ra rb e).elim Or.inl (fun e=>Or.inr (Or.inl e)))
    (fun e=>Or.inr (Or.inr e))

#print axioms expanded_weight
#print axioms total_inventory
#print axioms grouped_bound
end CoefficientPole.SplitOwnerReceipts
