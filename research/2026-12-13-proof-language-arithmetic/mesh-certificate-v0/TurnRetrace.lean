import TurnJoint
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}
variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}



variable {R : Site}

/-- A directed triangle of three strict short arcs cannot lie in
one open hemisphere, though every pair admits such a patch. -/
theorem three (s : Circle S) (t : Circle T) (r : Circle R)
    (x : Positive S T) (y : Positive T R) (z : Positive R S)
    (c : Circle C) (a : Positive C S) (b : Positive C T) (d : Positive C R) : False := by
  have w := balance (i:=true) (j:=true) (k:=true) (d:=false) c s t r x y a b d z
  exact (show (0:Int)≠1 by decide) w

theorem joint_zero (c : ∀ j, j≤n → Circle (X j)) (a : Joint n X) : SoftCount n X 0 := by
  obtain ⟨S,s,h⟩ := a
  let f : SignRow := fun _ => true
  refine ⟨⟨c,fun i j => .inr ⟨S,true,s,h i (Nat.le_of_lt j),h _ j⟩⟩,
    S,f,f,⟨s,h⟩,fun _ _ e => False.elim (e rfl),?_⟩
  have w (m : Nat) : flux f f m=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [flux,ih];rfl
  exact w n

theorem zero_only (c : SoftCount n X z) (e : ChartChord.SameSite (X 0) (X n))
    (a : Joint n X) : z=0 :=
  soft_unique c (joint_zero c.1.1 a) e
    (fun _ _ => ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩)

-- Visit three directions E,(-3,4)/5,(-3,-4)/5, then retrace; no antipodes.
def walk : Nat → Vertex
  | 1 => ⟨(-3,4),5,positive 4⟩
  | 2 => ⟨(-3,-4),5,positive 4⟩
  | 3 => ⟨(-3,4),5,positive 4⟩
  | _ => RealTurn.one

def retrace : Vertices := fun i => embed (walk i)

theorem walk_unit (i : Nat) : UnitVertex (walk i) := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i <;> rfl

private theorem step (i j : Nat) (v : hit 2 (walk i) (walk j)) : Positive (retrace i) (retrace j) :=
  realize (positive 1) (RealTurn.fix (walk_unit i) (ChartOrder.prec (positive 1)))
    (RealTurn.fix (walk_unit j) (ChartOrder.prec (positive 1))) v

theorem retrace_reject : ¬Joint 4 retrace := by
  rintro ⟨S,s,h⟩
  exact three (RealTurn.embedded (walk_unit 0)) (RealTurn.embedded (walk_unit 1))
    (RealTurn.embedded (walk_unit 2)) (step 0 1 (by unfold hit;decide))
    (step 1 2 (by unfold hit;decide)) (step 2 0 (by unfold hit;decide))
    s (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))

theorem retrace_accept : Strict 4 retrace ∧ SoftCount 4 retrace 0 ∧
    ChartChord.SameSite (retrace 0) (retrace 4) := by
  have u := accepted (n:=4) (X:=retrace) (k:=25) (F:=walk) (z:=0)
    (fun i _ => RealTurn.embedded (walk_unit i))
    (fun i _ => RealTurn.fix (walk_unit i) (ChartOrder.prec (positive 24))) (by decide)
  exact ⟨u.2,embeds u.1,fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

private theorem visit (i : Nat) :
    retrace i=retrace 0 ∨ retrace i=retrace 1 ∨ retrace i=retrace 2 := by
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    cases i with
    | zero => exact .inr (.inl rfl)
    | succ i =>
      cases i with
      | zero => exact .inr (.inr rfl)
      | succ i =>
        cases i
        · exact .inr (.inl rfl)
        exact .inl rfl

theorem pairwise_patch (i j : Nat) : Hemisphere (retrace i) (retrace j) := by
  apply (open_half (RealTurn.embedded (walk_unit i)) (RealTurn.embedded (walk_unit j))).mp
  have p (l : Nat) : Short (retrace l) (retrace l) :=
    pause (RealTurn.embedded (walk_unit l))
      ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  have a := step 0 1 (by unfold hit;decide)
  have b := step 1 2 (by unfold hit;decide)
  have c := step 2 0 (by unfold hit;decide)
  change Short (retrace i) (retrace j)
  rcases visit i with v|v|v <;> rcases visit j with w|w|w <;> rw [v,w] <;>
    first | exact p _ | exact .inl (.inl a) | exact .inl (.inl b) | exact .inl (.inl c)
          | exact .inl (.inr a) | exact .inl (.inr b) | exact .inl (.inr c)

#print axioms pairwise_patch
#print axioms three
#print axioms joint_zero
#print axioms zero_only
#print axioms walk_unit
#print axioms retrace_reject
#print axioms retrace_accept
#eval (softEmit 4 25 walk,(encloseAll 1 2 walk).isSome,(encloseAll 4 25 walk).isSome)
end TurnFlux
