import Init

namespace SharedPassing

abbrev Row := Nat × Nat

/-- Rows name two previously available summaries. The checker never
    evaluates the parent rows again. Index 0 is the single input step. -/
def replay {A : Type} (compose : A → A → A) :
    List Row → List A → Option (List A)
  | [], old => some old
  | (left,right)::rows, old =>
    match old[left]?, old[right]? with
    | some a, some b => replay compose rows (old ++ [compose a b])
    | _, _ => none

theorem replay_transport {A B : Type} (readback : A → B)
    (ca : A → A → A) (cb : B → B → B)
    (pres : ∀ a b, readback (ca a b)=cb (readback a) (readback b))
    (rows : List Row) (old : List A) :
    (replay ca rows old).map (List.map readback) =
      replay cb rows (old.map readback) := by
  induction rows generalizing old with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨l,r⟩
    simp only [replay, List.getElem?_map]
    cases hl : old[l]? <;> cases hr : old[r]? <;> simp only [hl, hr]
    · rfl
    · rfl
    · rfl
    · rw [ih, List.map_append]
      simp [pres]

def addRow (rows : List Row) (l r : Nat) : List Row × Nat :=
  (rows ++ [(l,r)], rows.length+1)

def doubleNode : Nat → (List Row × Nat) → List Row × Nat
  | 0, state => state
  | k+1, state => doubleNode k (addRow state.1 state.2 state.2)

/-- If the running index is k, doubling the index uses k self-compositions
    and appends the retained summary. A trailing one bit adds two rows. -/
def indexStep (state : Nat × (List Row × Nat)) (bit : Bool) :
    Nat × (List Row × Nat) :=
  let (k,rows,cur) := state
  let (more,mul) := doubleNode k (rows,cur)
  let (more,next) := addRow more mul cur
  if bit then
    let (more,doubled) := addRow more next next
    (k+k+1,addRow more doubled 0)
  else (k+k,more,next)

/-- Prefix one is implicit; output exposes both all-ones and one-more
    using a single additional row. No exponent, subtraction or unary
    trace construction occurs in the compiler or replay function. -/
def packedPair (rest : List Bool) : List Row × Nat × Nat :=
  let (_,rs,used) := rest.foldl indexStep (1,[],0)
  let (rs,full) := addRow rs used 0
  (rs,used,full)

def countPair (rest : List Bool) : Option (Nat × Nat × Nat) := do
  let (rows,used,full) := packedPair rest
  let out ← replay Nat.add rows [1]
  let a ← out[used]?
  let b ← out[full]?
  return (rows.length,a,b)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair128_checked :
    countPair (List.replicate 7 false) =
      some (135,340282366920938463463374607431768211455,
        340282366920938463463374607431768211456) := by decide

theorem forward_reference_rejected :
    replay Nat.add [(0,1)] [1] = none := rfl


theorem replay_size {A : Type} (compose : A → A → A) (rows : List Row)
    (old out : List A) (h : replay compose rows old = some out) :
    out.length = old.length + rows.length := by
  induction rows generalizing old with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    simp [←h]
  | cons row rows ih =>
    rcases row with ⟨l,r⟩
    cases hl : old[l]? <;> cases hr : old[r]? <;>
      simp only [replay,hl,hr] at h
    · contradiction
    · contradiction
    · contradiction
    · rw [ih _ h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

theorem replay_append {A : Type} (compose : A → A → A) (a b : List Row) (old : List A) :
    replay compose (a++b) old = (replay compose a old).bind (replay compose b) := by
  induction a generalizing old with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨l,r⟩
    simp only [List.cons_append,replay]
    cases hl : old[l]? <;> cases hr : old[r]? <;>
      simp only [Option.bind,hl,hr] <;> first | rfl | exact ih _

#print axioms replay_size
#print axioms replay_append

#print axioms replay_transport
#print axioms pair128_checked
#print axioms forward_reference_rejected
#eval countPair (List.replicate 7 false)
end SharedPassing
