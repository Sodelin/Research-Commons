import RatioSummary
set_option autoImplicit false
namespace RawRatio
open ModulusZone (Value)
open MovingWindow (atom)
open Summary

-- Moving the boundary between two cached fragments: an absent seam
-- means a fresh existential displacement, not the literal zero.
def concat : Summary → Summary → Summary
  | .empty, t => t
  | s, .empty => s
  | .nonzero, .nonzero => .nonzero
  | .nonzero, .zeroOnly | .nonzero, .drop | .drop, .zeroOnly => .drop
  | .zeroOnly, .zeroOnly => .zeroOnly
  | _, _ => .blocked

theorem identity (s : Summary) : concat .empty s=s ∧ concat s .empty=s := by
  cases s <;> exact ⟨rfl,rfl⟩

theorem concat_assoc (s t u : Summary) :
    concat (concat s t) u = concat s (concat t u) := by
  cases s <;> cases t <;> cases u <;> rfl

def mark : Option Value → Summary
  | none => .empty
  | some e => if bit e then .zeroOnly else .nonzero

def glue (s : Summary) (m : Option Value) (t : Summary) :=
  concat (concat s (mark m)) t

theorem fixed (s t : Summary) (m : Value) :
    glue s (some m) t = join s (bit m) t := by
  unfold glue
  rw [mark]
  cases bit m <;> cases s <;> cases t <;> rfl

theorem free (s t : Summary) : glue s none t = concat s t := by
  unfold glue
  rw [mark,(identity s).2]

theorem mixed_assoc (s t u : Summary) (m n : Option Value) :
    glue (glue s m t) n u = glue s m (glue t n u) := by
  unfold glue
  rw [concat_assoc (concat s (mark m)) t (mark n),
    concat_assoc (concat s (mark m)) (concat t (mark n)) u]

theorem concat_bits (s t : Summary) (x y : Bool) :
    allows (concat s t) x y = (allows (join s false t) x y || allows (join s true t) x y) := by
  cases s <;> cases t <;> cases x <;> cases y <;> rfl

private theorem distribute (a b c : Bool) :
    ((a || b) && c)=true ↔ (a && c)=true ∨ (b && c)=true := by
  cases a <;> cases b <;> cases c <;> constructor
  all_goals first | exact fun _ => Or.inl rfl
                  | exact fun _ => Or.inr rfl
                  | exact fun _ => rfl
                  | exact fun h => by cases h <;> contradiction

theorem two_tests (s t : Summary) (d w r : Value) :
    fast (concat s t) d w r=true ↔
      fast (join s false t) d w r=true ∨ fast (join s true t) d w r=true := by
  unfold fast
  rw [concat_bits]
  exact distribute _ _ _

theorem hidden (A B : Circuit) (d w r : Value) :
    fast (concat (summarize (erase A)) (summarize (erase B))) d w r=true ↔
      ∃ e, Factors (.via e A B) d w r := by
  apply (two_tests _ _ _ _ _).trans
  constructor
  · rintro (v|v)
    · exact ⟨atom 1,(fast_iff _ _ _ _).mp v⟩
    · exact ⟨atom 0,(fast_iff _ _ _ _).mp v⟩
  rintro ⟨e,f⟩
  have h := (fast_iff _ _ _ _).mpr f
  rw [erase,summarize] at h
  cases w : bit e <;> rw [w] at h
  · exact .inl h
  · exact .inr h

theorem erase_seam (A B : Circuit) (d w r : Value) :
    (∃ e, Factors (.via e A B) d w r) ↔
      Factors (.via (atom 1) A B) d w r ∨ Factors (.via (atom 0) A B) d w r :=
  (hidden A B d w r).symm.trans ((two_tests _ _ _ _ _).trans
    (or_congr (fast_iff (.via (atom 1) A B) d w r) (fast_iff (.via (atom 0) A B) d w r)))

-- Exact test for permission to forget a particular prescribed meeting
-- value for *every* external query, not just one favorable example.
theorem may_forget (A B : Circuit) (m : Value) :
    glue (summarize (erase A)) (some m) (summarize (erase B)) =
      glue (summarize (erase A)) none (summarize (erase B)) ↔
    ∀ d w r, (∃ e, Factors (.via e A B) d w r) → Factors (.via m A B) d w r := by
  rw [fixed,free]
  constructor
  · intro h d w r v
    apply (fast_iff _ _ _ _).mp
    rw [erase,summarize,h]
    exact (hidden A B d w r).mpr v
  intro h
  apply distinguish
  intro d w r
  exact ⟨fun f => (hidden A B d w r).mpr ⟨m,(fast_iff _ _ _ _).mp f⟩,
    fun f => (fast_iff (.via m A B) d w r).mpr (h d w r ((hidden A B d w r).mp f))⟩

#print axioms identity
#print axioms concat_assoc
#print axioms fixed
#print axioms free
#print axioms mixed_assoc
#print axioms concat_bits
#print axioms two_tests
#print axioms hidden
#print axioms erase_seam
#print axioms may_forget
end RawRatio
