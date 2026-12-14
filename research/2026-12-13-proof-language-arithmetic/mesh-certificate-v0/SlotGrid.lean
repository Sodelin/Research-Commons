import InventoryMeaning
set_option autoImplicit false

namespace SlotGrid
open TimeFreeIncidence
universe u
variable {S : Type u}

-- A relation supplies the orientation tag. No transitivity, totality,
-- size, natural-number labels, or direction metric is required.
def Valid (before : S → S → Prop) (x : S × S × Bool) : Prop :=
  if x.2.2 then before x.1 x.2.1 else ¬before x.2.1 x.1

abbrev Faces (before : S → S → Prop) := {x : S × S × Bool // Valid before x}

def fromSlots (before : S → S → Prop) [DecidableRel before] (x : S × S) : Faces before :=
  if h : before x.2 x.1 then ⟨(x.2,x.1,true),h⟩
  else ⟨(x.1,x.2,false),h⟩

def toSlots {before : S → S → Prop} (x : Faces before) : S × S :=
  if x.val.2.2 then (x.val.2.1,x.val.1) else (x.val.1,x.val.2.1)

theorem slot_round (before : S → S → Prop) [DecidableRel before] (p : S × S) :
    toSlots (fromSlots before p)=p := by
  unfold fromSlots
  split <;> cases p <;> rfl

theorem face_round (before : S → S → Prop) [DecidableRel before] (f : Faces before) :
    fromSlots before (toSlots f)=f := by
  rcases f with ⟨⟨a,b,t⟩,h⟩
  cases t
  · have e : ¬before b a := h
    simp [fromSlots,toSlots,e]
  · have e : before a b := h
    simp [fromSlots,toSlots,e]

def revealedGrid (before : S → S → Prop) [DecidableRel before] :
    Reindex (S × S) (Faces before) :=
  ⟨fromSlots before,toSlots,slot_round before,face_round before⟩

-- A chosen numerical model of the geometric grid is only an adapter.
-- The relational inventory type and its inverse maps above are unchanged.
theorem geometric_adapter (n : Nat) :
    InventoryMeaning.SameInventory (DirectTriangleGrid.Face n)
      (Faces (fun a b : Fin n => a<b)) :=
  InventoryMeaning.identification (InventoryMeaning.grid_faces_match_slots n)
    ⟨revealedGrid (fun a b : Fin n => a<b)⟩

#print axioms slot_round
#print axioms face_round
#print axioms revealedGrid
#print axioms geometric_adapter
end SlotGrid

/-!
# Triangular face inventory from slots

The core input is a type of slots and a decidable relation on a pair of
slots. Test that relation; either leave the pair in place and mark it
upright, or exchange the roles and mark it downward. The inverse knows
which case occurred from the mark. The maps are checked in both
directions. The core has no finite requirement, natural-number variable,
counting, recursive generator, or ordered traversal. The relation need
not be a linear order for this purely relational correspondence.

The actual geometric grid specializes the slots to numbered positions
and uses the strict comparison already present there. The adapter
establishes that this relational face inventory is the same inventory,
not that the relational result reconstructs the affine embedding,
neighbor lengths, mesh size, pole guards, or the continuum limit.
Removing numerical coordinates from the geometric adapter or the
analytical scale certificate remains a separate question.

Replay against the checked siblings InventoryMeaning.lean,
TimeFreeIncidence.lean, and DirectTriangleGrid.lean. Compile their
local oleans first and put that directory on the Lean import path.
-/
