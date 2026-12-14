import Init
set_option autoImplicit false

namespace PairPorts
universe u
structure Instruction where
  input : Type u
  output : Type u

def samePort (first second : Instruction.{u}) : Prop :=
  first.output = second.input

def copiedRight (f : Instruction.{u}) (C : Type u) : Instruction.{u} :=
  ⟨f.input × C,f.output × C⟩
def copiedLeft (B : Type u) (g : Instruction.{u}) : Instruction.{u} :=
  ⟨B × g.input,B × g.output⟩

def align (f g : Instruction.{u}) : Instruction.{u} :=
  ⟨f.input × g.input,f.output × g.output⟩

theorem shared_middle (f g : Instruction.{u}) :
    samePort (copiedRight f g.input) (copiedLeft f.output g) := rfl

def assoc (A B C : Type u) : ((A × B) × C) → A × (B × C) :=
  fun x => (x.1.1,x.1.2,x.2)
def unassoc (A B C : Type u) : A × (B × C) → ((A × B) × C) :=
  fun x => ((x.1,x.2.1),x.2.2)
theorem assoc_round (A B C : Type u) (x : (A × B) × C) :
    unassoc A B C (assoc A B C x)=x := by cases x with | mk a b => cases a; rfl
theorem unassoc_round (A B C : Type u) (x : A × (B × C)) :
    assoc A B C (unassoc A B C x)=x := by cases x with | mk a b => cases b; rfl

#print axioms shared_middle
#print axioms assoc_round
end PairPorts

namespace UnsignedBoundary
universe u v
structure Merge (M : Type u) where
  j : M → M → M
  assoc : ∀ a b c, j (j a b) c=j a (j b c)
  comm : ∀ a b, j a b=j b a

variable {M : Type u} (L : Merge M)

def join (x y : M × M) : M × M := (L.j x.1 y.1,L.j x.2 y.2)
def flip (x : M × M) : M × M := (x.2,x.1)
def diagonal (t : M) : M × M := (t,t)

theorem join_assoc (x y z : M × M) :
    join L (join L x y) z=join L x (join L y z) := by
  apply Prod.ext <;> exact L.assoc _ _ _

theorem join_comm (x y : M × M) : join L x y=join L y x := by
  apply Prod.ext <;> exact L.comm _ _

theorem join_left_comm (x y z : M × M) :
    join L x (join L y z)=join L y (join L x z) := by
  rw [←join_assoc,join_comm L x y,join_assoc]

theorem pair_is_diagonal (x : M × M) :
    join L x (flip x)=diagonal (L.j x.1 x.2) := by
  apply Prod.ext
  · rfl
  · exact L.comm _ _

-- One normalized packet may be supplied for any group of matched
-- incidences. Mere equality of keys without two opposite readings
-- does not produce this diagonal.
theorem append_paired (boundary tail interior : M × M) (t : M)
    (ht : tail = join L boundary (diagonal t)) :
    join L tail (join L interior (flip interior)) =
      join L boundary (diagonal (L.j t (L.j interior.1 interior.2))) := by
  rw [ht, pair_is_diagonal, join_assoc]
  rfl

def circuit {P : Type v} (read : P → P → M × M) (a b c : P) : M × M :=
  join L (join L (read a b) (read b c)) (read c a)

theorem four_faces {P : Type v} (read : P → P → M × M)
    (reverse : ∀ a b, read b a=flip (read a b)) (a b c p q r : P) :
    let d₁ := L.j (read p r).1 (read p r).2
    let d₂ := L.j (read q p).1 (read q p).2
    let d₃ := L.j (read r q).1 (read r q).2
    let outer := join L (join L (read a p) (read p b))
       (join L (join L (read b q) (read q c)) (join L (read c r) (read r a)))
    join L (join L (circuit L read a p r) (circuit L read p b q))
      (join L (circuit L read r q c) (circuit L read p q r)) =
        join L outer (diagonal (L.j d₁ (L.j d₂ d₃))) := by
  dsimp only [circuit]
  rw [reverse p r,reverse q p,reverse r q]
  have d : ∀ x y z : M × M, join L (join L x y) z=join L x (join L y z) :=
    join_assoc L
  have med (x y z : M × M) : join L x (join L y z)=join L y (join L x z) :=
    join_left_comm L x y z
  have tri : join L (join L (read p r) (flip (read p r)))
      (join L (join L (read q p) (flip (read q p)))
        (join L (read r q) (flip (read r q)))) =
        diagonal (L.j (L.j (read p r).1 (read p r).2)
          (L.j (L.j (read q p).1 (read q p).2) (L.j (read r q).1 (read r q).2))) := by
    rw [pair_is_diagonal,pair_is_diagonal,pair_is_diagonal]
    rfl
  rw [←tri]
  simp only [d,join_comm L,med]

#print axioms pair_is_diagonal
#print axioms append_paired
#print axioms four_faces
end UnsignedBoundary

/-!
Scope: ratio instructions here are typed pairs of ports, not maps between
unequal token sets. Copying by a displayed type aligns the middle port
literally. Rebracketing coordinates supplies the associativity comparison;
there is no numeric multiplication, division, chosen representative, or mesh
generator in these definitions. To interpret counts as ordinary ratios,
supply the finite cardinality bridge and nonempty denominator ports.

For the contour half, direction is represented only by the ordered endpoint
roles in the read interface. Flipping the order swaps the two unsigned
storage slots, as required by the explicit reverse-read law. A paired
interior receipt contributes the same token to both slots. The exact
output is a boundary pair with a diagonal added, not a claim of literal
equality of the raw packets. The proof works with an associative and
commutative merge, even without a neutral element, cancellation,
subtraction, signed numbers, order, coordinates or a recursion over
mesh depth. Arbitrary occurrence coverage and matching are still
separate: a four-face theorem requires the shown incidences, and combining
arbitrary supplied matches requires a valid roster or a separate aggregation
interface. No arbitrary-resolution mesh generator is proved here.

Do not match numerical receipts just because two edges occupy the same
geometric segment. For the reciprocal on the real edge from one to three,
one coarse midpoint gives one, whereas the two half-edge samples give
sixteen fifteenths. Use identical atomic receipts, or pay the bisection
defect established in MidpointRatio.lean. This example is an arithmetic
regression, not a claim about raw endpoint-role pairing.
-/
