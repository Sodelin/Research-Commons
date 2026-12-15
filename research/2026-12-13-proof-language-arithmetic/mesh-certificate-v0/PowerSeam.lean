import PowerCircuit
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs xs ys : List (Claim n)}

/-- Only coordinates effective on both sides need a common reading. -/
def AgreesOnSeam (xs ys : List (Claim n)) (f g : Row n) :=
  ∀ i,mask xs i=true → mask ys i=true → f i=g i

theorem seam_fit (xs ys : List (Claim n)) :
    (∃ z,Fits (xs++ys) z) ↔ ∃ f g,Fits xs f ∧ Fits ys g ∧ AgreesOnSeam xs ys f g := by
  constructor
  · rintro ⟨z,p⟩
    exact ⟨z,z,fun a m=>p a ((cat ..).mpr (.inl m)),
      fun a m=>p a ((cat ..).mpr (.inr m)),fun _ _ _=>rfl⟩
  rintro ⟨f,g,u,v,h⟩
  let z : Row n := fun i=>if mask xs i then f i else g i
  have l := all_stable xs z f (fun i t=>if_pos t)
  have r : all ys z=all ys g := by
    apply all_stable
    intro i t
    unfold z
    split
    next p => exact h i p t
    rfl
  refine ⟨z,?_⟩
  intro a m
  cases (cat ..).mp m with
  | inl p => exact (all_ok xs z).mp (l.trans ((all_ok xs f).mpr u)) a p
  | inr p => exact (all_ok ys z).mp (r.trans ((all_ok ys g).mpr v)) a p

private theorem splitRows {us : List (Claim n)} (s : us.Sublist (ts++rs)) :
    ∃ xs ys,us=xs++ys ∧ xs.Sublist ts ∧ ys.Sublist rs := by
  induction ts generalizing us with
  | nil => exact ⟨[],us,rfl,.slnil,s⟩
  | cons a ts ih =>
    rw [List.cons_append] at s
    cases s with
    | cons _ p =>
      obtain ⟨xs,ys,e,q,r⟩ := ih p
      exact ⟨xs,ys,e,.cons a q,r⟩
    | cons₂ _ p =>
      obtain ⟨xs,ys,e,q,r⟩ := ih p
      exact ⟨a::xs,ys,congrArg (List.cons a) e,.cons₂ a q,r⟩

private theorem joinRows (p : xs.Sublist ts) (q : ys.Sublist rs) :
    (xs++ys).Sublist (ts++rs) := by
  induction p with
  | slnil => exact q
  | cons a _ ih => exact .cons a ih
  | cons₂ a _ ih => exact .cons₂ a ih

private theorem binJoin (b : Binary ts) (d : Binary rs) : Binary (ts++rs) :=
  fun a m=>((cat ..).mp m).elim (b a) (d a)

private theorem joinedLength (xs ys : List (Claim n)) :
    (xs++ys).length=xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add ..).symm

/-- Exact support pricing even when the systems overlap. Eliminates any need
    to compare local witnesses outside their shared effective coordinates. -/
theorem seam_budget (b : Binary ts) (d : Binary rs) (k : Nat) :
    MaskBudget (ts++rs) k ↔ ∃ xs ys : List (Claim n),xs.Sublist ts ∧ ys.Sublist rs ∧
      xs.length+ys.length≤k ∧ ∀ f g,Fits xs f → Fits ys g → ¬AgreesOnSeam xs ys f g := by
  apply (support_exact _ (binJoin b d) k).symm.trans
  constructor
  · rintro ⟨us,s,h,no⟩
    obtain ⟨xs,ys,e,p,q⟩ := splitRows s
    subst us
    rw [joinedLength] at h
    refine ⟨xs,ys,p,q,h,?_⟩
    intro f g u v w
    obtain ⟨z,t⟩ := (seam_fit xs ys).mpr ⟨f,g,u,v,w⟩
    exact no z t
  rintro ⟨xs,ys,p,q,h,no⟩
  refine ⟨xs++ys,joinRows p q,?_,?_⟩
  · rw [joinedLength]
    exact h
  intro z t
  obtain ⟨f,g,u,v,w⟩ := (seam_fit xs ys).mp ⟨z,t⟩
  exact no f g u v w

private theorem activeSub (p : xs.Sublist ts) (i : Fin n) (a : mask xs i=true) :
    mask ts i=true := by
  cases e : mask ts i with
  | true => rfl
  | false =>
    have h := (mask_ok xs i).mpr (fun t m=>(mask_ok ts i).mp e t (p.subset m))
    exact False.elim (Bool.false_ne_true (h.symm.trans a))

/-- For disjoint effective supports the optimal price is the lower of the
    two prices; a satisfiable side behaves as if its price were infinite. -/
theorem disjoint_budget (b : Binary ts) (d : Binary rs)
    (apart : ∀ i,mask ts i=true → mask rs i=true → False) (k : Nat) :
    MaskBudget (ts++rs) k ↔ MaskBudget ts k ∨ MaskBudget rs k := by
  constructor
  · intro h
    obtain ⟨xs,ys,p,q,l,no⟩ := (seam_budget b d k).mp h
    have u : Binary xs := fun a m=>b a (p.subset m)
    have v : Binary ys := fun a m=>d a (q.subset m)
    cases e : decideSource xs u with
    | inr bs => exact .inl ((support_exact ts b k).mp
        ⟨xs,p,Nat.le_trans (Nat.le_add_right ..) l,check_sound _ u _ bs.property⟩)
    | inl f =>
      cases t : decideSource ys v with
      | inr bs => exact .inr ((support_exact rs d k).mp
          ⟨ys,q,Nat.le_trans (Nat.le_add_left ..) l,check_sound _ v _ bs.property⟩)
      | inl g => exact False.elim (no f g ((branches xs u).1 _ e) ((branches ys v).1 _ t)
          (fun i a c=>False.elim (apart i (activeSub p i a) (activeSub q i c))))
  intro h
  apply (support_exact _ (binJoin b d) k).mp
  cases h with
  | inl x =>
    obtain ⟨xs,p,l,no⟩ := (support_exact ts b k).mpr x
    exact ⟨xs,p.trans (List.sublist_append_left ..),l,no⟩
  | inr y =>
    obtain ⟨ys,q,l,no⟩ := (support_exact rs d k).mpr y
    exact ⟨ys,q.trans (List.sublist_append_right ..),l,no⟩

#print axioms seam_fit
#print axioms seam_budget
#print axioms disjoint_budget
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once

