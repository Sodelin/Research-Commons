import MarkedCycle
set_option autoImplicit false
namespace FreeProofAction.MarkedCycle
open ActionPrimes
variable {V : Type} {d p : Body} {L : Body → V}

-- Identification of *every* valid rotation, including the original lap.
theorem rotations (h : Shortest L p) (w : Body) :
    Rotation L w ↔ FactorsInto (.app p) w := by
  have q : Rotation L w ↔ SameFuture L w .x := by
    constructor <;> intro f t
    · rw [splice_comm t w,splice_zero_right,f]
    · rw [splice_comm w t,f,splice_zero_right]
  apply q.trans
  apply (quotient h w .x).trans
  apply Iff.trans _ ((observe p w).trans (entails_iff _ _))
  exact ⟨fun e => congrArg (fun s : Slot p => s.val) e,fun e => Subtype.ext e⟩

def word (f : Slot d → V) (n : Body) := f (state d n)

theorem lap (f : Slot d → V) : Rotation (word f) (.app d) := by
  intro t
  unfold word state
  rw [interpret_splice,period]

-- A finite output table with decidable equality suffices to *compute*
-- the least positive rotation. The proof rules do not require enumeration
-- of all suffixes or an externally supplied shortest-length certificate.
section
variable [DecidableEq V]

def testRotation (f : Slot d → V) (w : Body) : Decidable (Rotation (word f) w) :=
  match scanPrefix (fun t => word f (splice w t) ≠ word f t)
      (fun _ => inferInstance) d with
  | .hit t bad _ _ => isFalse (fun h => bad (h t))
  | .miss no => isTrue ((rotate_test (lap f) w).mpr (by
      intro t ht
      cases decEq (word f (splice w t)) (word f t) with
      | isTrue e => exact e
      | isFalse e => exact False.elim (no t ht e)))

def compile (f : Slot d → V) : {p : Body // Shortest (word f) p} :=
  match scanPrefix (fun p => Rotation (word f) (.app p))
      (fun p => testRotation f (.app p)) d with
  | .hit p ok _ least => ⟨p,ok,least⟩
  | .miss no => False.elim (no d (prefix_refl _) (lap f))

theorem divisor (f : Slot d → V) :
    FactorsInto (.app (compile f).val) (.app d) :=
  (rotations (compile f).property _).mp (lap f)

theorem compiled (f : Slot d → V) (n : Body) :
    output (word f) (compile f).val (state (compile f).val n) = f (state d n) :=
  realizes (compile f).property.1 n

theorem optimal (f : Slot d → V) {A : Type} (next : A → A) (start : A) (read : A → V)
    (exactly : ∀ n, read (interpret next start n)=f (state d n)) :
    ∃ embed : Fin (rank (.app (compile f).val)) → A, ∀ i j, embed i=embed j → i=j :=
  minimum (compile f).property next start read exactly

theorem same_slot (f : Slot d → V) (u v : Body) :
    state (compile f).val u=state (compile f).val v ↔
    ∀ t, PrefixLE t d → f (state d (splice t u)) = f (state d (splice t v)) :=
  (quotient (compile f).property u v).symm.trans (one_lap (lap f) u v)
end

#print axioms rotations
#print axioms lap
#print axioms testRotation
#print axioms compile
#print axioms divisor
#print axioms compiled
#print axioms optimal
#print axioms same_slot

-- Six positions: flat, alternating, every third, every sixth.
private def six := Body.app (Body.app (Body.app double))
private def positions (f : Slot six → Bool) := rank (.app (compile f).val)
#eval (positions (fun _ => false), positions (fun s => readBit unit s.val),
  positions (fun s => readBit double s.val), positions (fun s => readBit six s.val))
end FreeProofAction.MarkedCycle
