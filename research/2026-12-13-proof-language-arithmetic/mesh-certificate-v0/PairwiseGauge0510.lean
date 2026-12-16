import Init
set_option autoImplicit false
namespace CoefficientPole.PairwiseGauge0510
universe u v
structure GroupLaw (G : Type v) where
  unit : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  leftUnit : ∀ a, mul unit a = a
  rightUnit : ∀ a, mul a unit = a
  leftInv : ∀ a, mul (inv a) a = unit
  rightInv : ∀ a, mul a (inv a) = unit

variable {I : Type u} {G : Type v} (L : GroupLaw G)

def realizes (d : I → I → G) (f : I → G) : Prop :=
  ∀ i j, L.mul (L.inv (f i)) (f j)=d i j

def triangles (d : I → I → G) : Prop :=
  ∀ i j k, L.mul (d i j) (d j k)=d i k

theorem displacement (f : I → G) (i j : I) :
    L.mul (f i) (L.mul (L.inv (f i)) (f j))=f j := by
  rw [←L.assoc,L.rightInv,L.leftUnit]

theorem necessary {d : I → I → G} {f : I → G} (F : realizes L d f) :
    triangles L d := by
  intro i j k
  rw [←F i j,←F j k,←F i k,L.assoc,displacement L f j k]

/-- A single arbitrarily named anchor reconstructs one placement.
    No orientation of pairs or traversal of edges is needed. -/
theorem reconstruct {d : I → I → G} (T : triangles L d) (o : I) :
    realizes L d (fun i => d o i) := by
  intro i j
  have E := congrArg (L.mul (L.inv (d o i))) (T o i j)
  rw [←L.assoc,L.leftInv,L.leftUnit] at E
  exact E.symm

theorem exact (o : I) (d : I → I → G) :
    (∃ f, realizes L d f) ↔ triangles L d :=
  ⟨fun ⟨_,F⟩ => necessary L F,fun T => ⟨fun i => d o i,reconstruct L T o⟩⟩

/-- Two placements have equal observed pairwise readings if and only if
    one common left multiplication carries every entry of one to the other. -/
theorem observedExactlyGauge (o : I) (f g : I → G) :
    (∀ i j, L.mul (L.inv (f i)) (f j)=L.mul (L.inv (g i)) (g j)) ↔
      ∃ a, ∀ i, g i=L.mul a (f i) := by
  constructor
  · intro E
    refine ⟨L.mul (g o) (L.inv (f o)),fun i => ?_⟩
    rw [L.assoc,E o i,displacement L g o i]
  · rintro ⟨a,H⟩ i j
    have W : L.mul (g i) (L.mul (L.inv (f i)) (f j))=g j := by
      rw [H i,L.assoc,displacement L f i j,←H j]
    have Q := congrArg (L.mul (L.inv (g i))) W
    rw [←L.assoc,L.leftInv,L.leftUnit] at Q
    exact Q

theorem starDetermine {d e : I → I → G} (D : triangles L d) (E : triangles L e) (o : I)
    (H : ∀ i, d o i=e o i) (i j : I) : d i j=e i j := by
  have A := reconstruct L D o i j
  have B := reconstruct L E o i j
  change L.mul (L.inv (d o i)) (d o j)=d i j at A
  rw [H i,H j] at A
  exact A.symm.trans B

theorem badTriangle {d : I → I → G} {i j k : I}
    (B : L.mul (d i j) (d j k)≠d i k) : ¬∃ f, realizes L d f :=
  fun ⟨_,F⟩ => B (necessary L F i j k)

def bits : GroupLaw Bool where
  unit := false
  mul := Bool.xor
  inv := id
  assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  leftUnit := fun a => by cases a <;> rfl
  rightUnit := fun a => by cases a <;> rfl
  leftInv := fun a => by cases a <;> rfl
  rightInv := fun a => by cases a <;> rfl

inductive Receiver where | a | b | c

def conflicting : Receiver → Receiver → Bool
  | .a,.c | .c,.a => true
  | _,_ => false

/-- Every individual comparison can be met; no common placement can
    meet the straight a-c reading and the composed a-b-c reading. -/
theorem edgewiseYetImpossible :
    (∀ i j, ∃ f : Receiver → Bool, bits.mul (bits.inv (f i)) (f j)=conflicting i j)
    ∧ ¬∃ f, realizes bits conflicting f := by
  constructor
  · intro i j
    cases i <;> cases j <;> first
      | exact ⟨fun _ => false,rfl⟩
      | exact ⟨fun x => match x with | .c => true | _ => false,rfl⟩
  · exact badTriangle bits (i:=.a) (j:=.b) (k:=.c) (fun E => Bool.noConfusion E)

#print axioms exact
#print axioms observedExactlyGauge
#print axioms starDetermine
#print axioms edgewiseYetImpossible
end CoefficientPole.PairwiseGauge0510

