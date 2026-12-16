import Init
set_option autoImplicit false
namespace ObservableCompression0450
variable {Whole Description : Type}

/-- The description is an incidence relation; neither selecting a report
    nor selecting a representative is an input. -/
abbrev Reports (W D : Type) := W → D → Prop

def Stable (r : Reports Whole Description) (p : Whole → Prop) : Prop :=
  ∀ x y d, r x d → r y d → p x → p y

structure Meaning (r : Reports Whole Description) (p : Whole → Prop)
    (q : Description → Prop) : Prop where
  record : ∀ w d, r w d → p w → q d
  recover : ∀ w d, r w d → q d → p w

def observed (r : Reports Whole Description) (p : Whole → Prop) (d : Description) : Prop :=
  ∃ w, r w d ∧ p w

theorem enough {r : Reports Whole Description} {p : Whole → Prop} (H : Stable r p) :
    Meaning r p (observed r p) where
  record w d R P := ⟨w,R,P⟩
  recover w d R G := by
    obtain ⟨v,S,Q⟩ := G
    exact H v w d S R Q

theorem necessary {r : Reports Whole Description} {p : Whole → Prop}
    {q : Description → Prop} (H : Meaning r p q) : Stable r p :=
  fun x y d X Y P => H.recover y d Y (H.record x d X P)

theorem collision {r : Reports Whole Description} {p : Whole → Prop}
    {x y : Whole} {d : Description} (X : r x d) (Y : r y d) (P : p x) (Q : ¬p y) :
    ¬∃ q, Meaning r p q :=
  fun ⟨_,H⟩ => Q (necessary H x y d X Y P)

theorem realizedUnique {r : Reports Whole Description} {p : Whole → Prop}
    {q u : Description → Prop} (Q : Meaning r p q) (U : Meaning r p u)
    {w : Whole} {d : Description} (R : r w d) : q d ↔ u d :=
  ⟨fun h => U.record w d R (Q.recover w d R h),fun h => Q.record w d R (U.recover w d R h)⟩

/-- Keeping every property is materially stronger than keeping one. -/
theorem retainAll {r : Reports Whole Description}
    (unique : ∀ x y d, r x d → r y d → x=y) (p : Whole → Prop) :
    Meaning r p (observed r p) :=
  enough (fun x y d X Y H => unique x y d X Y ▸ H)

theorem allForcesUnique {r : Reports Whole Description}
    (H : ∀ p : Whole → Prop, ∃ q, Meaning r p q)
    {x y : Whole} {d : Description} (X : r x d) (Y : r y d) : x=y := by
  obtain ⟨_,Q⟩ := H (fun v => x=v)
  exact necessary Q x y d X Y rfl

def sameBits (w : Bool × Bool) : Prop := w.1=w.2
def leftRead (w : Bool × Bool) (d : Bool) : Prop := w.1=d
def rightRead (w : Bool × Bool) (d : Bool) : Prop := w.2=d
def jointRead (w d : Bool × Bool) : Prop := w=d

theorem jointButNotMarginal :
    (∃ q, Meaning jointRead sameBits q) ∧
      (¬∃ q, Meaning leftRead sameBits q) ∧ (¬∃ q, Meaning rightRead sameBits q) := by
  refine ⟨⟨_,retainAll (fun _ _ _ X Y => X.trans Y.symm) _⟩,?_,?_⟩
  · exact collision (r:=leftRead) (p:=sameBits) (x:=(false,false)) (y:=(false,true)) (d:=false)
      rfl rfl rfl (by change ¬ (false = true); decide)
  · exact collision (r:=rightRead) (p:=sameBits) (x:=(false,false)) (y:=(true,false)) (d:=false)
      rfl rfl rfl (by change ¬ (true = false); decide)

#print axioms enough
#print axioms necessary
#print axioms collision
#print axioms realizedUnique
#print axioms allForcesUnique
#print axioms jointButNotMarginal
end ObservableCompression0450
