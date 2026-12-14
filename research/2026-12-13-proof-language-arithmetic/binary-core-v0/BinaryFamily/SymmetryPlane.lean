import BinaryFamily.SwitchClock

namespace SquareRules

abbrev Corner := Bool × Bool

def turn := SwitchClock.tick
def mirror := SwitchClock.swap

theorem mirror_twice (x : Corner) : mirror (mirror x)=x := by
  cases x; rfl

theorem mirror_turn_mirror (x : Corner) :
    mirror (turn (mirror x)) = SwitchClock.undo x := by
  cases x; rfl

inductive Phase where
  | front | right | back | left
  deriving DecidableEq, Repr

def rotate (p : Phase) (x : Corner) : Corner :=
  match p with
  | .front => x
  | .right => turn x
  | .back => turn (turn x)
  | .left => turn (turn (turn x))

abbrev Move := Phase × Bool

def applies (p : Move) (x : Corner) : Corner :=
  rotate p.1 (if p.2 then mirror x else x)

def observePair (m : Move) : Corner × Corner :=
  (applies m (false,false), applies m (false,true))

theorem two_probes_distinguish (m n : Move) : observePair m = observePair n → m=n := by
  rcases m with ⟨a,b⟩
  rcases n with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem any_one_probe_insufficient (x : Corner) :
    ∃ m n : Move, m ≠ n ∧ applies m x = applies n x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b
  · exact ⟨(.front,false),(.front,true),by decide,rfl⟩
  · exact ⟨(.front,false),(.back,true),by decide,rfl⟩
  · exact ⟨(.front,false),(.back,true),by decide,rfl⟩
  · exact ⟨(.front,false),(.front,true),by decide,rfl⟩

#print axioms mirror_turn_mirror
#print axioms two_probes_distinguish
#print axioms any_one_probe_insufficient
end SquareRules

namespace UnsignedPlane

abbrev Ports (A : Type) := A × A
abbrev Plane (A : Type) := Ports A × Ports A

def turn {A : Type} (z : Plane A) : Plane A := (z.2.swap,z.1)
def mirror {A : Type} (z : Plane A) : Plane A := (z.1,z.2.swap)
def backTurn {A : Type} (z : Plane A) : Plane A := (z.2,z.1.swap)

theorem double_turn {A : Type} (z : Plane A) :
    turn (turn z) = (z.1.swap,z.2.swap) := rfl

theorem turn_four {A : Type} (z : Plane A) :
    turn (turn (turn (turn z)))=z := by
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rfl

theorem conjugate_turn {A : Type} (z : Plane A) :
    mirror (turn (mirror z)) = backTurn z := by
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rfl

/-- The numerical interpretation is separate. The switches and their
    identities above work for arbitrary entries, without this map. -/
def read (x : Ports Nat) : Int := (x.1 : Int)-(x.2 : Int)

def gaussian (x y : Int × Int) : Int × Int :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

theorem gaussian_unit_turn (z : Plane Nat) :
    (read (turn z).1, read (turn z).2) = gaussian (0,1) (read z.1,read z.2) := by
  apply Prod.ext
  · simp [turn, read, gaussian, Prod.swap]
    omega
  · simp [turn, read, gaussian]

theorem gaussian_unit_squared : gaussian (0,1) (0,1)=(-1,0) := by decide

theorem gaussian_action_faithful (x y : Int × Int)
    (h : ∀ z, gaussian x z = gaussian y z) : x=y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simpa [gaussian] using h (1,0)


/-- Same symmetries, different carriers: two switches on one side, and
    two pairs of ports on the other. The witnesses need not be numbers. -/
def encode {A : Type} (blank marked : A) : SquareRules.Corner → Plane A
  | (false,false) => ((marked,blank),(blank,blank))
  | (false,true) => ((blank,blank),(marked,blank))
  | (true,true) => ((blank,marked),(blank,blank))
  | (true,false) => ((blank,blank),(blank,marked))

theorem encode_turn {A : Type} (u v : A) (c : SquareRules.Corner) :
    encode u v (SquareRules.turn c) = turn (encode u v c) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem encode_mirror {A : Type} (u v : A) (c : SquareRules.Corner) :
    encode u v (SquareRules.mirror c) = mirror (encode u v c) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- Transport exists even if marker and blank coincide. To preserve
    distinctions, however, the two tokens must be distinguishable. -/
theorem distinct_encoding {A : Type} {u v : A} (distinct : u ≠ v)
    (c d : SquareRules.Corner) (eq : encode u v c = encode u v d) : c=d := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [encode,distinct,Ne.symm distinct,Prod.mk.injEq] at *

#print axioms encode_turn
#print axioms encode_mirror
#print axioms distinct_encoding


theorem gaussian_composes (x y z : Int × Int) :
    gaussian (gaussian x y) z = gaussian x (gaussian y z) := by
  apply Prod.ext <;>
    simp only [gaussian, Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_assoc] <;>
    omega

#print axioms gaussian_composes

#print axioms double_turn
#print axioms turn_four
#print axioms conjugate_turn
#print axioms gaussian_unit_turn
#print axioms gaussian_unit_squared
#print axioms gaussian_action_faithful
end UnsignedPlane
