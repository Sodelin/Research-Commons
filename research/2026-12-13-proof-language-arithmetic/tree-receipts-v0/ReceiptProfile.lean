import ReceiptTree
set_option autoImplicit false
namespace ReceiptProfile
universe u v
def compact {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ) : List α → List α
  | [] => []
  | a :: rest =>
    let small := compact profile rest
    if profile a ∈ small.map profile then small else a :: small

theorem row_origin {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (rows : List α) (a : α) (h : a ∈ compact profile rows) : a ∈ rows := by
  induction rows with
  | nil => exact h
  | cons b bs ih =>
    simp only [compact] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with eq | ht
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons_of_mem _ (ih ht)

theorem profile_exact {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (rows : List α) (k : κ) :
    k ∈ (compact profile rows).map profile ↔ k ∈ rows.map profile := by
  induction rows generalizing k with
  | nil => rfl
  | cons a rest ih =>
    simp only [compact,List.map_cons,List.mem_cons]
    split
    · rename_i h
      rw [ih] at h
      rw [ih]
      constructor
      · exact Or.inr
      · rintro (rfl | m)
        · exact h
        · exact m
    · simp only [List.map_cons,List.mem_cons,ih]

theorem demand_exact {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (rows : List α) (want : κ → Prop) :
    (∃ a, a ∈ compact profile rows ∧ want (profile a)) ↔
      ∃ a, a ∈ rows ∧ want (profile a) := by
  constructor
  · rintro ⟨a,h,hw⟩
    exact ⟨a,row_origin _ _ _ h,hw⟩
  · rintro ⟨a,h,hw⟩
    have hit := (profile_exact profile rows (profile a)).mpr (List.mem_map_of_mem h)
    obtain ⟨b,hb,hp⟩ := List.mem_map.mp hit
    exact ⟨b,hb,hp.symm ▸ hw⟩

theorem one_each {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (rows : List α) : ((compact profile rows).map profile).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [compact]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h,ih⟩

def demo : List (Bool × Nat) := [(false, 3), (true, 8), (false, 5)]
theorem demo_keeps_actual_rows : compact Prod.fst demo = [(true, 8), (false, 5)] := by decide

#print axioms row_origin
#print axioms profile_exact
#print axioms demand_exact
#print axioms one_each
#print axioms demo_keeps_actual_rows
end ReceiptProfile

namespace ReceiptProfile
universe u v
theorem any_exact {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (rows : List α) (want : κ → Bool) :
    (compact profile rows).any (fun a => want (profile a)) =
      rows.any (fun a => want (profile a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  exact demand_exact profile rows (fun k => want k = true)

def run {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (edge : α → κ → Bool) : ReceiptTree.Tree α → List α
  | .leaf rows => compact profile rows
  | .fork rows l r =>
    let ls := run profile edge l
    let rs := run profile edge r
    compact profile (rows.filter (fun a =>
      ls.any (fun b => edge a (profile b)) && rs.any (fun b => edge a (profile b))))

theorem run_eq {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (edge : α → κ → Bool) (t : ReceiptTree.Tree α) :
    run profile edge t = compact profile (ReceiptTree.keep (fun a b => edge a (profile b)) t) := by
  induction t with
  | leaf rows => rfl
  | fork rows l r hl hr =>
    simp only [run,ReceiptTree.keep,hl,hr]
    congr 1
    apply List.filter_congr
    intro a _
    rw [any_exact, any_exact]

theorem run_witness {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (edge : α → κ → Bool) (t : ReceiptTree.Tree α) (a : α)
    (h : a ∈ run profile edge t) :
    ReceiptTree.feasible (fun x y => edge x (profile y)) t a := by
  rw [run_eq] at h
  exact (ReceiptTree.keep_exact _ _ _).mp (row_origin _ _ _ h)

#print axioms any_exact
#print axioms run_eq
#print axioms run_witness
end ReceiptProfile
