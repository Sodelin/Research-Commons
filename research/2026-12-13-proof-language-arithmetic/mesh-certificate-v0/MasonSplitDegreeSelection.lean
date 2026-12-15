import MasonFullSyntheticInventory
set_option autoImplicit false
namespace CoefficientPole.SplitDegreeSelection
open IntegerSynthetic IntegerCenter GlobalWronskianRow GlobalWronskianBudget
open IntegerDegree (Bound Degree bound_step derivative_coeff_zero)
open FullSyntheticInventory (Full full_degree)
open ThreeOwnerBudget (Owner owner_order)
open ListDegree (coefficients)
open IntegerHost (rules)
open OrdinaryProduct (derivative)
open CenteredWronskian (wronskian wronskian_zero)

private theorem nil_mul_left (p q : Series Int) (h : ∀ k,p k=0) (k : Nat) :
    mul rules p q k=0 :=
  (zeroL (show Vanish rules p (k+1) from fun i _=>h i) q) k (Nat.lt_succ_self k)

private theorem nil_mul_right (p q : Series Int) (h : ∀ k,q k=0) (k : Nat) :
    mul rules p q k=0 :=
  (zeroR (show Vanish rules q (k+1) from fun i _=>h i) p) k (Nat.lt_succ_self k)

theorem constant_left_cap {p q : List Int} {j : Nat}
    (P : Bound (coefficients p) 0) (Q : Bound (coefficients q) (j+1)) :
    Bound (coefficients (row p q)) j := by
  intro k h
  have d (i : Nat) : derivative rules (coefficients p) i=0 :=
    (derivative_coeff_zero _ _).mpr (P (i+1) (Nat.zero_lt_succ _))
  have l := nil_mul_left _ (coefficients q) d k
  have R := Degree.support_mul (A:=rules) (p:=coefficients p)
    (q:=derivative rules (coefficients q)) P ((bound_step _ _).mpr Q) k ((Nat.zero_add j).symm ▸ h)
  apply (coefficient p q k).trans
  change mul rules (derivative rules (coefficients p)) (coefficients q) k-
    mul rules (coefficients p) (derivative rules (coefficients q)) k=0
  have r : mul rules (coefficients p) (derivative rules (coefficients q)) k=0 := R
  rw [l,r]
  exact PairArithmetic.diag _

theorem constant_right_cap {p q : List Int} {i : Nat}
    (P : Bound (coefficients p) (i+1)) (Q : Bound (coefficients q) 0) :
    Bound (coefficients (row p q)) i := by
  intro k h
  have d (n : Nat) : derivative rules (coefficients q) n=0 :=
    (derivative_coeff_zero _ _).mpr (Q (n+1) (Nat.zero_lt_succ _))
  have r := nil_mul_right (coefficients p) _ d k
  have L := Degree.support_mul (A:=rules) (p:=derivative rules (coefficients p))
    (q:=coefficients q) ((bound_step _ _).mpr P) Q k h
  apply (coefficient p q k).trans
  change mul rules (derivative rules (coefficients p)) (coefficients q) k-
    mul rules (coefficients p) (derivative rules (coefficients q)) k=0
  have l : mul rules (derivative rules (coefficients p)) (coefficients q) k=0 := L
  rw [l,r]
  exact PairArithmetic.diag _

theorem arbitrary_pair_cap {p q : List Int} {i j k : Nat}
    (P : Bound (coefficients p) i) (Q : Bound (coefficients q) j) (align : i+j=k+1) :
    Bound (coefficients (row p q)) k := by
  cases i with
  | zero =>
    rw [Nat.zero_add] at align
    exact constant_left_cap P (align ▸ Q)
  | succ i =>
    cases j with
    | zero => exact constant_right_cap (align ▸ P) Q
    | succ j =>
      have e : i+j+1=k := Nat.succ.inj ((Nat.succ_add i (j+1)).symm.trans align)
      exact e ▸ cap_row P Q

private theorem app_weight (p q : List RootSpec) : weight (p++q)=weight p+weight q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons u p ih =>
    change u.2+weight (p++q)=(u.2+weight p)+weight q
    exact (congrArg (u.2+·) ih).trans (Nat.add_assoc _ _ _).symm

private theorem app_len (p q : List RootSpec) : (p++q).length=p.length+q.length := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons u p ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private theorem shuffle (a b c d : Nat) : a+b+(c+d)=a+c+(b+d) := by
  rw [Nat.add_assoc a b,Nat.add_assoc a c,←Nat.add_assoc b c,Nat.add_comm b c,Nat.add_assoc c b]

theorem total_slots (a b c : List RootSpec) :
    weight (a++b++c)+(a++b++c).length=
      (weight a+a.length)+(weight b+b.length)+(weight c+c.length) := by
  rw [app_weight,app_weight,app_len,app_len,shuffle (weight a+weight b) (weight c)
    (a.length+b.length) c.length,shuffle (weight a) (weight b) a.length b.length]

private theorem cancelLe (m a b : Nat) (h : m+a≤m+b) : a≤b := by
  induction m with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add] at h
    exact h
  | succ m ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem allocate_third (rs : List RootSpec) (w k d : Nat)
    (used : weight rs≤k) (total : weight rs+rs.length=w+d) (pair : w=k+1) :
    d<rs.length := by
  have h := Nat.add_le_add_right used rs.length
  rw [total,pair,Nat.succ_add] at h
  exact cancelLe k _ _ h

theorem three_degrees (a b c : List Int) (ra rb rc : List RootSpec)
    (fa : Full ra a) (fb : Full rb b) (fc : Full rc c)
    (relation : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (distinct : (ra++rb++rc).Pairwise (fun u v=>u.1≠v.1))
    (owners : ∀ z,z∈ra++rb++rc → Owner a b c z) {site : RootSpec}
    (present : site∈ra++rb++rc)
    (pa : 0<(weight rb+rb.length)+(weight rc+rc.length))
    (pb : 0<(weight ra+ra.length)+(weight rc+rc.length))
    (pc : 0<(weight ra+ra.length)+(weight rb+rb.length)) :
    weight ra+ra.length<(ra++rb++rc).length ∧
    weight rb+rb.length<(ra++rb++rc).length ∧
    weight rc+rc.length<(ra++rb++rc).length := by
  let rs := ra++rb++rc
  let i := weight ra+ra.length
  let j := weight rb+rb.length
  let d := weight rc+rc.length
  have P : Bound (coefficients a) i := (full_degree fa).1
  have Q : Bound (coefficients b) j := (full_degree fb).1
  have C : Bound (coefficients c) d := (full_degree fc).1
  have eq₁ (k : Nat) : coefficients (row c b) k=coefficients (row a b) k :=
    (coefficient c b k).trans
      (((AdditiveWronskian.triple (coefficients a) (coefficients b) (coefficients c) relation k).2).trans
        (coefficient a b k).symm)
  have eq₂ (k : Nat) : coefficients (row a c) k=coefficients (row a b) k :=
    (coefficient a c k).trans
      (((AdditiveWronskian.triple (coefficients a) (coefficients b) (coefficients c) relation k).1).trans
        (coefficient a b k).symm)
  have localOrder : ∀ z,z∈rs → IntegerVanishing.ExactOrder (centered z.1 (row a b)) z.2 :=
    fun z e=>owner_order eq₁ (owners z e)
  have take (cap : Nat) (h : Bound (coefficients (row a b)) cap) : weight rs≤cap :=
    budget a b rs cap h distinct (fun z e=>(localOrder z e).1) site.1 site.2 (localOrder site present).2
  have total : weight rs+rs.length=i+j+d := total_slots ra rb rc
  have pair (u v e : Nat) (positive : 0<u+v)
      (cap : ∀ k,u+v=k+1 → Bound (coefficients (row a b)) k)
      (eq : weight rs+rs.length=(u+v)+e) : e<rs.length := by
    cases hx : u+v with
    | zero => exact False.elim (Nat.not_lt_zero _ (hx ▸ positive))
    | succ k => exact allocate_third rs (u+v) k e (take k (cap k hx)) eq hx
  refine ⟨pair d j i ?_ (fun k h l t=>(eq₁ l).symm.trans (arbitrary_pair_cap C Q h l t)) ?_,
    pair i d j pb (fun k h l t=>(eq₂ l).symm.trans (arbitrary_pair_cap P C h l t)) ?_,
    pair i j d pc (fun k h=>arbitrary_pair_cap P Q h) total⟩
  · exact Nat.add_comm j d ▸ pa
  · exact total.trans (by rw [Nat.add_assoc, Nat.add_comm i (j+d), Nat.add_comm j d])
  · exact total.trans (Nat.add_right_comm i j d)

#print axioms constant_left_cap
#print axioms arbitrary_pair_cap
#print axioms total_slots
#print axioms three_degrees
end CoefficientPole.SplitDegreeSelection

