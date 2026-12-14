import Init
import Init.Omega
set_option autoImplicit false

namespace ReceiptBoundary

-- A local observation occurrence. Equal labels need not globally have equal values.
structure Sample where
  label : Nat
  value : Int
  deriving DecidableEq, Repr

structure Row where
  left : Sample
  right : Sample
  contribution : Int
  lower : Int
  upper : Int
  deriving Repr

def Row.error (r : Row) : Int := r.right.value-r.left.value-r.contribution
def Row.valid (r : Row) : Prop := r.lower≤r.error ∧ r.error≤r.upper

private theorem sum_append (as bs : List Int) :
    (as++bs).sum=as.sum+bs.sum := by
  induction as with
  | nil => simp only [List.nil_append,List.sum_nil,Int.zero_add]
  | cons a as ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]

private theorem sum_perm {as bs : List Int} (h : as.Perm bs) : as.sum=bs.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ l r => exact l.trans r

private theorem sum_map_le {α : Type} (xs : List α) (a b : α → Int)
    (hh : ∀ e ∈ xs, a e≤b e) : (xs.map a).sum≤(xs.map b).sum := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons e xs ih =>
    exact Int.add_le_add (hh e (List.Mem.head xs))
      (ih (fun q hq => hh q (List.Mem.tail _ hq)))

private theorem row_columns (rs : List Row) :
    (rs.map Row.error).sum =
      (rs.map (fun r => r.right.value)).sum-
      (rs.map (fun r => r.left.value)).sum-(rs.map Row.contribution).sum := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,Row.error,ih]
    omega

def boundary (start finish : List Sample) (rs : List Row) : Prop :=
  (finish++rs.map Row.left).Perm (start++rs.map Row.right)


def pull (a : Sample) : List Sample → Option (List Sample)
  | [] => none
  | x::xs => if x=a then some xs else (pull a xs).map (fun ys => x::ys)

theorem pull_sound (a : Sample) (xs ys : List Sample) (h : pull a xs=some ys) :
    (a::ys).Perm xs := by
  induction xs generalizing ys with
  | nil => change none=some ys at h; cases h
  | cons x xs ih =>
    by_cases eq : x=a
    · subst x
      rw [pull,if_pos (rfl : a=a)] at h
      have he := Option.some.inj h
      rw [he]
    · rw [pull,if_neg eq] at h
      cases hrec : pull a xs with
      | none => rw [hrec] at h; change none=some ys at h; cases h
      | some rest =>
        rw [hrec] at h
        change some (x::rest)=some ys at h
        have he := Option.some.inj h
        subst ys
        exact (List.Perm.swap x a rest).trans ((ih rest hrec).cons x)

def consume : List Sample → List Sample → Bool
  | [], ys => ys.isEmpty
  | a::xs, ys =>
    match pull a ys with
    | none => false
    | some rest => consume xs rest

theorem consume_sound (xs ys : List Sample) (h : consume xs ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons a ys => contradiction
  | cons a xs ih =>
    cases e : pull a ys with
    | none => simp only [consume,e,Bool.false_eq_true] at h
    | some rest =>
      have hh : consume xs rest := by simpa only [consume,e] using h
      exact ((ih rest hh).cons a).trans (pull_sound a ys rest e)


theorem pull_exists (a : Sample) (ys : List Sample) (h : a ∈ ys) : ∃ zs, pull a ys=some zs := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    by_cases e : y=a
    · exact ⟨ys,by rw [pull,if_pos e]⟩
    · have t : a∈ys := (List.mem_cons.mp h).resolve_left (fun v => e v.symm)
      obtain ⟨zs,hz⟩ := ih t
      exact ⟨y::zs,by rw [pull,if_neg e,hz]; rfl⟩

theorem consume_complete (xs ys : List Sample) (h : xs.Perm ys) : consume xs ys := by
  induction xs generalizing ys with
  | nil =>
    have e : ys=[] := h.symm.eq_nil
    subst ys
    decide
  | cons a xs ih =>
    have hmem : a∈ys := h.mem_iff.mp (List.Mem.head xs)
    obtain ⟨rest,e⟩ := pull_exists a ys hmem
    have p : (a::xs).Perm (a::rest) := h.trans (pull_sound a ys rest e).symm
    have q : xs.Perm rest := List.Perm.cons_inv p
    simpa only [consume,e] using ih rest q

def checkBoundary (start finish : List Sample) (rs : List Row) : Bool :=
  consume (finish++rs.map Row.left) (start++rs.map Row.right)

theorem check_boundary_sound (start finish : List Sample) (rs : List Row)
    (h : checkBoundary start finish rs) : boundary start finish rs :=
  consume_sound _ _ h

-- This proof has no induction on a mesh, no path traversal, and no function parameter.
theorem exact_balance (start finish : List Sample) (rs : List Row)
    (cert : boundary start finish rs) :
    (rs.map Row.error).sum =
      (finish.map Sample.value).sum-(start.map Sample.value).sum-
      (rs.map Row.contribution).sum := by
  have h := sum_perm (cert.map Sample.value)
  simp only [List.map_append,List.map_map, Function.comp_def,sum_append] at h
  rw [row_columns]
  omega

theorem tagged_receipt_without_function (start finish : List Sample) (rs : List Row)
    (matched : checkBoundary start finish rs)
    (rowsValid : ∀ e ∈ rs, e.valid) :
    (rs.map Row.lower).sum≤
        (finish.map Sample.value).sum-(start.map Sample.value).sum-(rs.map Row.contribution).sum ∧
      (finish.map Sample.value).sum-(start.map Sample.value).sum-(rs.map Row.contribution).sum≤
        (rs.map Row.upper).sum := by
  rw [←exact_balance start finish rs (check_boundary_sound start finish rs matched)]
  exact ⟨sum_map_le rs _ _ (fun e h => (rowsValid e h).1),sum_map_le rs _ _ (fun e h => (rowsValid e h).2)⟩

def reversed (r : Row) : Row where
  left := r.right
  right := r.left
  contribution := -r.contribution
  lower := -r.upper
  upper := -r.lower

theorem reversed_sound (r : Row) (h : r.valid) : (reversed r).valid := by
  unfold Row.valid Row.error reversed at *
  simp only at *
  constructor <;> omega


theorem equal_value_rows_block (start finish : List Sample) (rs : List Row)
    (h : ∀ e ∈ rs, e.left.value=e.right.value)
    (gap : (finish.map Sample.value).sum≠(start.map Sample.value).sum) :
    ¬boundary start finish rs := by
  intro cert
  have eq := sum_perm (cert.map Sample.value)
  simp only [List.map_append,List.map_map, Function.comp_def,sum_append] at eq
  have l := sum_map_le rs (fun r => r.left.value) (fun r => r.right.value)
    (fun e he => by dsimp only; rw [h e he]; exact Int.le_refl _)
  have r := sum_map_le rs (fun r => r.right.value) (fun r => r.left.value)
    (fun e he => by dsimp only; rw [h e he]; exact Int.le_refl _)
  exact gap (by omega)

def exStart : Sample := ⟨0,0⟩
def exTransit₁ : Sample := ⟨1,3⟩
def exTransit₂ : Sample := ⟨1,7⟩
def exFinish : Sample := ⟨2,10⟩
def exRows : List Row :=
  [⟨exTransit₂,exFinish,3,0,0⟩,
   ⟨exStart,exTransit₁,3,0,0⟩,
   ⟨exTransit₁,exTransit₂,4,0,0⟩]

theorem different_observations_same_label :
    exTransit₁.label=exTransit₂.label ∧ exTransit₁.value≠exTransit₂.value ∧
    checkBoundary [exStart] [exFinish] exRows := by decide

theorem no_function_stress (F : Nat → Int) :
    ¬(F exTransit₁.label=exTransit₁.value ∧ F exTransit₂.label=exTransit₂.value) := by
  intro h
  have e := different_observations_same_label
  rw [e.1,h.2] at h
  exact e.2.1 h.1.symm


theorem exact_checker (start finish : List Sample) (rs : List Row) :
    checkBoundary start finish rs ↔ boundary start finish rs :=
  ⟨check_boundary_sound start finish rs,consume_complete _ _⟩

#print axioms exact_checker
#print axioms equal_value_rows_block
#print axioms different_observations_same_label
#print axioms no_function_stress
#print axioms exact_balance
#print axioms check_boundary_sound
#print axioms tagged_receipt_without_function
#print axioms reversed_sound
end ReceiptBoundary
