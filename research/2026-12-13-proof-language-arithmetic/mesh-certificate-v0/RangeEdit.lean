import Init
set_option autoImplicit false
namespace RangeEdit
structure Bracket where
  low : Int
  high : Int
  deriving DecidableEq, Repr
def add (a b : Bracket) : Bracket := ⟨a.low+b.low,a.high+b.high⟩
def narrow (new old : Bracket) : Prop := old.low≤new.low ∧ new.high≤old.high
def encloses (b : Bracket) (x : Int) : Prop := b.low≤x ∧ x≤b.high
def replaceTotal (current old new : Bracket) : Bracket :=
  ⟨current.low-old.low+new.low,current.high-old.high+new.high⟩
inductive Crumb where
  | left : Bracket → Crumb
  | right : Bracket → Crumb
def fill : List Crumb → Bracket → Bracket
  | [], b => b
  | .left sibling :: rest, b => fill rest (add b sibling)
  | .right sibling :: rest, b => fill rest (add sibling b)
theorem add_sound {a b : Bracket} {x y : Int}
    (hx : encloses a x) (hy : encloses b y) : encloses (add a b) (x+y) := by
  dsimp [encloses,add] at *
  omega
theorem fill_replace (ctx : List Crumb) (old new : Bracket) :
    fill ctx new = replaceTotal (fill ctx old) old new := by
  induction ctx generalizing old new with
  | nil =>
    cases old; cases new
    simp [fill,replaceTotal]
  | cons side rest ih =>
    cases side with
    | left b =>
      simp only [fill]
      rw [ih (add old b) (add new b)]
      cases old; cases new; cases b; cases fill rest (add _ _)
      simp only [replaceTotal,add,Bracket.mk.injEq]
      omega
    | right b =>
      simp only [fill]
      rw [ih (add b old) (add b new)]
      cases old; cases new; cases b; cases fill rest (add _ _)
      simp only [replaceTotal,add,Bracket.mk.injEq]
      omega
theorem fill_narrows (ctx : List Crumb) (old new : Bracket) (h : narrow new old) :
    narrow (fill ctx new) (fill ctx old) := by
  rw [fill_replace ctx old new]
  dsimp [narrow,replaceTotal] at *
  omega
structure Cell where
  left : Int
  right : Int
  bracket : Bracket
  deriving DecidableEq, Repr
def editGate (old new : Cell) : Bool :=
  decide (old.left = new.left ∧ old.right = new.right)
theorem editGate_exact (old new : Cell) :
    editGate old new = true ↔ old.left = new.left ∧ old.right = new.right := by
  simp [editGate]
def fixedSides : List Crumb := [.right ⟨0,1⟩, .left ⟨9,16⟩]
theorem square_old : fill fixedSides ⟨2,18⟩ = ⟨11,35⟩ := by decide
theorem square_new : fill fixedSides ⟨5,13⟩ = ⟨14,30⟩ := by decide
theorem moved_cut_rejected :
    editGate ⟨0,2,⟨2,2⟩⟩ ⟨0,3,⟨3,3⟩⟩ = false := by decide
theorem stale_neighbor_wrong :
    add ⟨3,3⟩ ⟨2,2⟩ ≠ ⟨4,4⟩ := by decide
#print axioms add_sound
#print axioms fill_replace
#print axioms fill_narrows
#print axioms editGate_exact
#print axioms square_new
#print axioms moved_cut_rejected
end RangeEdit
