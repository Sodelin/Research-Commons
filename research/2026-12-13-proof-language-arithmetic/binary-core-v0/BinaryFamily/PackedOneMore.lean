import BinaryFamily.Binary

namespace PackedOneMore

open FamilyBinary

-- A round carries two compact outputs: all-ones and its immediate neighbor.
def oneBit : Bin → Bin
  | .zero => .pos .one
  | .pos p => .pos (.odd p)

def pack : List Unit → Bin × Pos
  | [] => (.zero,.one)
  | _::plan =>
    let prev := pack plan
    (oneBit prev.1, .even prev.2)

theorem one_bit_keeps_neighbor (b : Bin) (p : Pos) (h : b.inc = .pos p) :
    (oneBit b).inc = .pos (.even p) := by
  cases b with
  | zero =>
    change Bin.pos .one = Bin.pos p at h
    cases h
    rfl
  | pos q =>
    change Bin.pos q.inc = Bin.pos p at h
    cases h
    rfl

theorem carries_one_more (plan : List Unit) :
    (pack plan).1.inc = .pos (pack plan).2 := by
  induction plan with
  | nil => rfl
  | cons bit rest ih => exact one_bit_keeps_neighbor _ _ ih

/-- Read the certificate from low bit to high bit, checking just one
    constructor per stage. No unary body, addition, or exponent is built. -/
def verifyAllOnes : List Unit → Bin → Bool
  | [], .zero => true
  | [_], .pos .one => true
  | _ :: second :: tail, .pos (.odd p) => verifyAllOnes (second::tail) (.pos p)
  | _, _ => false

theorem verify_correct (plan : List Unit) (b : Bin) :
    verifyAllOnes plan b = true ↔ b = (pack plan).1 := by
  induction plan generalizing b with
  | nil =>
    cases b <;> simp [verifyAllOnes,pack]
  | cons h plan ih =>
    cases plan with
    | nil =>
      cases b with
      | zero => simp [verifyAllOnes,pack,oneBit]
      | pos p => cases p <;> simp [verifyAllOnes,pack,oneBit]
    | cons h' rest =>
      cases b with
      | zero =>
        cases hq : (pack rest).1 <;> simp [verifyAllOnes,pack,oneBit,hq]
      | pos p =>
        cases p with
        | one => cases hq : (pack rest).1 <;> simp [verifyAllOnes,pack,oneBit,hq]
        | even p => cases hq : (pack rest).1 <;> simp [verifyAllOnes,pack,oneBit,hq]
        | odd p =>
          have hPrev : (pack (h'::rest)).1 = .pos
              (match (pack rest).1 with
              | .zero => .one
              | .pos q => .odd q) := by
            cases hq : (pack rest).1 <;> simp [pack,oneBit,hq]
          simp only [verifyAllOnes,ih,hPrev,pack,oneBit,Bin.pos.injEq,Pos.odd.injEq]
          cases hq : (pack rest).1 <;> simp [hq]

/-- A separate conventional audit of the neighbor; no exponent in the
    compiler or checker. -/
theorem neighbor_value (plan : List Unit) :
    (pack plan).2.value = 2 ^ plan.length := by
  induction plan with
  | nil => rfl
  | cons _ rest ih =>
    change 2 * (pack rest).2.value = 2 ^ (rest.length + 1)
    rw [ih,Nat.pow_succ,Nat.mul_comm]

theorem subtraction_free_readback (plan : List Unit) :
    (pack plan).1.value + 1 = 2 ^ plan.length := by
  have h := congrArg Bin.value (carries_one_more plan)
  rw [Bin.inc_value, Bin.value, neighbor_value] at h
  exact h


/-- The adjacent answer is derived, not a second certificate field. -/
def checkOneField (plan : List Unit) (candidate : Bin) : Option Bin :=
  if verifyAllOnes plan candidate then some candidate.inc else none

theorem check_one_field_exact (plan : List Unit) (candidate neighbor : Bin) :
    checkOneField plan candidate = some neighbor ↔
      candidate = (pack plan).1 ∧ neighbor = .pos (pack plan).2 := by
  cases h : verifyAllOnes plan candidate
  · have hn : candidate ≠ (pack plan).1 := fun eq =>
      Bool.noConfusion (h.symm.trans ((verify_correct plan candidate).mpr eq))
    simp [checkOneField,h,hn]
  · have he := (verify_correct plan candidate).mp h
    rw [he] at h
    subst candidate
    rw [checkOneField,h,if_pos rfl,carries_one_more]
    constructor
    · intro eq
      exact ⟨rfl,(Option.some.inj eq).symm⟩
    · intro eq
      exact congrArg some eq.2.symm

/-- Generic local law for a proof summary, not a claim that an arbitrary
    program has a compact, computationally cheap summary.
    The only rule assumed here is associativity of composition. -/
theorem summary_step {S : Type} (compose : S → S → S)
    (assoc : ∀ a b c, compose (compose a b) c = compose a (compose b c))
    {tick used ahead : S} (h : compose tick used = ahead) :
    compose tick (compose used ahead) = compose ahead ahead := by
  rw [← assoc, h]

#print axioms check_one_field_exact
#print axioms summary_step

#print axioms one_bit_keeps_neighbor
#print axioms carries_one_more
#print axioms verify_correct
#print axioms subtraction_free_readback

#eval verifyAllOnes (List.replicate 128 ()) (pack (List.replicate 128 ())).1
#eval verifyAllOnes (List.replicate 128 ()) (pack (List.replicate 127 ())).1
#eval (pack (List.replicate 128 ())).2.value
end PackedOneMore
