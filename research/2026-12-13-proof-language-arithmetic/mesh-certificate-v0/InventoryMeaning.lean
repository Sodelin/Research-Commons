import TimeFreeIncidence
import DirectTriangleGrid
set_option autoImplicit false

namespace InventoryMeaning
open TimeFreeIncidence
universe u v w

-- A size statement, not an algorithm that assigns a numeral.
def SameInventory (A : Type u) (B : Type v) : Prop := Nonempty (Reindex A B)

theorem identification {A : Type u} {B : Type v} {C : Type w}
    (ab : SameInventory A B) (bc : SameInventory B C) :
    SameInventory A C := by
  obtain ⟨f⟩ := ab
  obtain ⟨g⟩ := bc
  exact ⟨{
    send := fun a => g.send (f.send a)
    receive := fun c => f.receive (g.receive c)
    back := fun a => (congrArg f.receive (g.back (f.send a))).trans (f.back a)
    forth := fun c => (congrArg g.send (f.forth (g.receive c))).trans (g.forth c)
  }⟩

-- Pairs distribute over two alternatives by retaining the supplied tag.
-- No numeral, multiplication, addition, clock or induction is involved.
def copiedAlternatives (A : Type u) (B : Type v) (C : Type w) :
    Reindex (A × Sum B C) (Sum (A × B) (A × C)) where
  send
    | (a,.inl b) => .inl (a,b)
    | (a,.inr c) => .inr (a,c)
  receive
    | .inl (a,b) => (a,.inl b)
    | .inr (a,c) => (a,.inr c)
  back x := by
    rcases x with ⟨a,s⟩
    cases s <;> rfl
  forth x := by
    cases x with
    | inl p => cases p; rfl
    | inr p => cases p; rfl

-- Empty and one occurrence are already distinguishable by the existence
-- of an actual occurrence, without assigning either a number.
theorem empty_not_unit : ¬SameInventory Empty Unit := by
  intro h
  obtain ⟨f⟩ := h
  exact Empty.elim (f.receive ())

-- Giving a two-occurrence inventory one common label cannot recover its
-- size as a one-to-one match: the labels are not the occurrence set.
theorem single_label_not_two_occurrences : ¬SameInventory Bool Unit := by
  intro h
  obtain ⟨f⟩ := h
  have q : f.send false = f.send true := by
    cases f.send false
    cases f.send true
    rfl
  have impossible : false=true :=
    (f.back false).symm.trans ((congrArg f.receive q).trans (f.back true))
  exact Bool.noConfusion impossible

open DirectTriangleGrid

def boxInventory (n : Nat) : Reindex (Square n) (Fin n × Fin n) where
  send q := (⟨q.val.1,q.property.1⟩,⟨q.val.2,q.property.2⟩)
  receive xy := ⟨(xy.1.val,xy.2.val),⟨xy.1.isLt,xy.2.isLt⟩⟩
  back q := by cases q; rfl
  forth xy := by cases xy; rfl

theorem grid_faces_match_slots (n : Nat) :
    SameInventory (Face n) (Fin n × Fin n) :=
  identification
    ⟨⟨toSquare n,fromSquare n,face_roundtrip n,square_roundtrip n⟩⟩
    ⟨boxInventory n⟩

abbrev Boundary (n : Nat) := {o : Occ // valid n o ∧ outer n o}

def boundaryInventory (n : Nat) : Reindex (Boundary n) (Side × Fin n) where
  send o := (o.val.side,⟨boundaryIndex o.val,(boundary_complete n o.val o.property.1 o.property.2).1⟩)
  receive k := ⟨fromBoundary n k.2.val k.1,
    ⟨(boundary_sound n k.2.val k.1 k.2.isLt).1,
      (boundary_sound n k.2.val k.1 k.2.isLt).2.1⟩⟩
  back o := Subtype.ext (boundary_complete n o.val o.property.1 o.property.2).2
  forth k := by
    apply Prod.ext
    · rcases k with ⟨s,r⟩
      cases s <;> rfl
    · apply Fin.ext
      exact (boundary_sound n k.2.val k.1 k.2.isLt).2.2

#print axioms boundaryInventory
#print axioms identification
#print axioms copiedAlternatives
#print axioms empty_not_unit
#print axioms single_label_not_two_occurrences
#print axioms grid_faces_match_slots
end InventoryMeaning

/-!
# A number as a statement of matching

SameInventory says that a two-way occurrence match exists. It does not
choose a preferred labeling, count occurrences, or read a clock. Keeping
an explicit witness makes transport constructive. The unnumbered laws
above use pairing and tagged alternatives. Empty, singleton, and two
distinct occurrences are not conflated. In particular a common label can
erase size information.

The grid specialization identifies every face with a pair of slots and
every boundary occurrence with a side and a slot. Natural-number indices
are already present in this geometry: these are recognition results, not
an assumption-free construction of the naturals or infinity. The source
does not assign integrand values to slots, and their cardinality alone
does not determine a contour integral.

To replay with stock Lean, put this file, TimeFreeIncidence.lean, and
DirectTriangleGrid.lean in one directory; build the latter two to local
oleans, then check this file with that directory on the Lean import path.
-/
