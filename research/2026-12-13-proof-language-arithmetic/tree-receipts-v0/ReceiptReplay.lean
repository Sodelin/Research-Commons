import ReceiptProfile
set_option autoImplicit false
namespace ReceiptReplay
universe u v
inductive Trace (α : Type u) where
  | leaf : α → Trace α
  | fork : α → Trace α → Trace α → Trace α
  deriving Repr, DecidableEq
def root {α : Type u} : Trace α → α
  | .leaf a => a
  | .fork a _ _ => a

def attach {α : Type u} (edge : α → α → Bool) (l r : List (Trace α)) (a : α) :
    Option (Trace α) :=
  match l.find? (fun b => edge a (root b)), r.find? (fun c => edge a (root c)) with
  | some b, some c => some (.fork a b c)
  | _, _ => none

theorem attach_roots {α : Type u} (edge : α → α → Bool) (l r : List (Trace α)) (rows : List α) :
    (rows.filterMap (attach edge l r)).map root =
      rows.filter (fun a => (l.map root).any (edge a) && (r.map root).any (edge a)) := by
  have hits (xs : List (Trace α)) (a : α) :
      (xs.map root).any (edge a) = (xs.find? (fun b => edge a (root b))).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, List.find?_isSome]
    constructor
    · rintro ⟨x,h,hx⟩
      obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      exact ⟨b,hb,e.symm ▸ hx⟩
    · rintro ⟨b,hb,h⟩
      exact ⟨root b,List.mem_map_of_mem hb,h⟩
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    rw [List.filterMap_cons,List.filter_cons,hits,hits]
    rw [←ih]
    unfold attach
    cases hl : l.find? (fun b => edge a (root b)) <;>
      cases hr : r.find? (fun b => edge a (root b)) <;> simp only [hl,hr,root,Option.isSome, Bool.false_and, Bool.true_and, List.map_cons] <;> rfl

def emit {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (edge : α → κ → Bool) : ReceiptTree.Tree α → List (Trace α)
  | .leaf rows => ReceiptProfile.compact (profile ∘ root) (rows.map Trace.leaf)
  | .fork rows l r =>
    ReceiptProfile.compact (profile ∘ root)
      (rows.filterMap (attach (fun a b => edge a (profile b))
        (emit profile edge l) (emit profile edge r)))

theorem compact_roots {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (rs : List (Trace α)) :
    (ReceiptProfile.compact (profile ∘ root) rs).map root =
      ReceiptProfile.compact profile (rs.map root) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have same : ((ReceiptProfile.compact (profile ∘ root) rs).map root).map profile =
        (ReceiptProfile.compact (profile ∘ root) rs).map (profile ∘ root) := List.map_map
    rw [ih] at same
    simp only [ReceiptProfile.compact,List.map_cons,Function.comp_apply,←same]
    split <;> simp [ih]

theorem emit_roots {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (edge : α → κ → Bool) (t : ReceiptTree.Tree α) :
    (emit profile edge t).map root = ReceiptProfile.run profile edge t := by
  induction t with
  | leaf rows =>
    simp only [emit,ReceiptProfile.run,compact_roots,List.map_map]
    rw [show root ∘ Trace.leaf = @id α from rfl,List.map_id]
  | fork rows l r hl hr =>
    simp only [emit,ReceiptProfile.run,compact_roots,attach_roots,hl,hr]

def valid {α : Type u} (edge : α → α → Bool) : ReceiptTree.Tree α → Trace α → Prop
  | .leaf rows, .leaf a => a ∈ rows
  | .fork rows l r, .fork a b c =>
    a ∈ rows ∧ edge a (root b) = true ∧ edge a (root c) = true ∧
      valid edge l b ∧ valid edge r c
  | _, _ => False

theorem emit_valid {α : Type u} {κ : Type v} [DecidableEq κ] (profile : α → κ)
    (edge : α → κ → Bool) (t : ReceiptTree.Tree α) (w : Trace α)
    (h : w ∈ emit profile edge t) : valid (fun x y => edge x (profile y)) t w := by
  induction t generalizing w with
  | leaf rows =>
    have z := ReceiptProfile.row_origin _ _ _ h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp z
    exact ha
  | fork rows l r hl hr =>
    have z := ReceiptProfile.row_origin _ _ _ h
    obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp z
    unfold attach at eq
    cases el : (emit profile edge l).find? (fun b => edge a (profile (root b))) with
    | none => simp [el] at eq
    | some b =>
      cases er : (emit profile edge r).find? (fun c => edge a (profile (root c))) with
      | none => simp [el,er] at eq
      | some c =>
        simp only [el,er,Option.some.injEq] at eq
        subst w
        have hbl : edge a (profile (root b)) = true := List.find?_some (p := fun z : Trace α => edge a (profile (root z))) el
        have hbr : edge a (profile (root c)) = true := List.find?_some (p := fun z : Trace α => edge a (profile (root z))) er
        exact ⟨ha,hbl,hbr,
          hl _ (List.mem_of_find?_eq_some el),hr _ (List.mem_of_find?_eq_some er)⟩

theorem example_trace :
    emit id ReceiptTree.matchBit ReceiptTree.feasibleExample =
      [.fork true (.leaf true) (.fork true (.leaf true) (.leaf true))] := by decide
theorem no_example_trace :
    emit id ReceiptTree.matchBit ReceiptTree.badExample = [] := by decide
#print axioms emit_roots
#print axioms emit_valid
#print axioms example_trace
#print axioms no_example_trace
end ReceiptReplay
