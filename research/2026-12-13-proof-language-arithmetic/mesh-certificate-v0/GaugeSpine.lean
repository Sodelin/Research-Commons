import GaugeCache
set_option autoImplicit false
namespace GaugeReplay
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open EndpointMotion (add)
open AdjacentSplice (Same)
open RelationalTail (Family Supply Lower Upper)
open ReverseLocal (atPoint)
open GaugeWindow (increment)
open CutAudit (lt)

-- Pass the remainder once, without copying lists or deciding arithmetic.
def prepend : Tree → Value → Tree → Tree
  | .cell p q r, m, z => .fork m (.cell p q r) z
  | .fork m s t, n, z => prepend s m (prepend t n z)

def spine : Tree → Tree
  | .cell p q r => .cell p q r
  | .fork m s t => prepend s m (spine t)

def matchSpine (s t : Tree) : Bool := matchTree (spine s) (spine t)

variable {m n x y a b p q l u : Value} {s t v w : Tree} {P : Value → Family} {k : Int}

theorem prepend_append (s : Tree) (m : Value) (t : Tree) (n : Value) (v : Tree) :
    prepend (prepend s m t) n v = prepend s m (prepend t n v) := by
  induction s generalizing m t with
  | cell => rfl
  | fork i g h ih jh =>
    rw [prepend,ih,jh,prepend]

theorem flatten (s : Tree) (m : Value) (t : Tree) :
    prepend (spine s) m t = prepend s m t := by
  induction s generalizing m t with
  | cell => rfl
  | fork i g h ih jh =>
    rw [spine,prepend_append,jh,prepend]

theorem rotate (m n : Value) (s t v : Tree) :
    spine (.fork n (.fork m s t) v) = spine (.fork m s (.fork n t v)) := rfl

private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private def plus (u v : Result) : Result := ⟨add u.low v.low, add u.high v.high, add u.score v.score⟩

private theorem run_prepend (s : Tree) (m : Value) (t : Tree) (x y : Value) :
    run (prepend s m t) x y = plus (run s x m) (run t m y) := by
  induction s generalizing x m t with
  | cell => rfl
  | fork i g h ih jh =>
    rw [prepend,ih,jh,run]
    dsimp only [plus]
    rw [assoc,assoc,assoc]

theorem run_spine (s : Tree) (x y : Value) : run (spine s) x y = run s x y := by
  induction s generalizing x with
  | cell => rfl
  | fork m g h _ jh =>
    rw [spine,run_prepend,jh]
    rfl

private theorem valid_prepend (s : Tree) (m : Value) (t : Tree) (x y : Value) :
    Valid P (prepend s m t) x y ↔ Supply (atPoint P m) ∧ Valid P s x m ∧ Valid P t m y := by
  induction s generalizing x m t with
  | cell => exact Iff.rfl
  | fork i g h ih jh =>
    apply (ih i (prepend h m t) x).trans
    constructor
    · rintro ⟨si,e,d⟩
      obtain ⟨sm,f,r⟩ := (jh m t i).mp d
      exact ⟨sm,⟨si,e,f⟩,r⟩
    · rintro ⟨sm,⟨si,e,f⟩,r⟩
      exact ⟨si,e,(jh m t i).mpr ⟨sm,f,r⟩⟩

theorem valid_spine (s : Tree) (x y : Value) : Valid P (spine s) x y ↔ Valid P s x y := by
  induction s generalizing x with
  | cell => exact Iff.rfl
  | fork m g h _ jh =>
    apply (valid_prepend g m (spine h) x y).trans
    exact ⟨fun ⟨v,d,e⟩ => ⟨v,d,(jh m).mp e⟩,fun ⟨v,d,e⟩ => ⟨v,d,(jh m).mpr e⟩⟩

theorem reshape (r : matchSpine s t=true) (h : Same x a) (g : Same y b)
    (lo : Same p l) (hi : Same q u) :
    (Valid P s x y ↔ Valid P t a b) ∧ Same (run s x y).score (run t a b).score ∧
    check k (run s x y) = check k (run t a b) ∧
    accept k p q (run s x y) = accept k l u (run t a b) := by
  obtain ⟨v,w⟩ := replay (P:=P) (k:=k) ((match_iff (spine s) (spine t)).mp r) h g lo hi
  rw [run_spine,run_spine] at w
  exact ⟨(valid_spine _ _ _).symm.trans (v.trans (valid_spine _ _ _)),w⟩

theorem reuse_spine (d : Valid P s x y) (ok : accept k p q (run s x y)=true)
    (m : reuse (spine s) (spine t) x y p q a b l u=true) :
    Valid P t a b ∧ accept k l u (run t a b)=true ∧
    Lower (increment P a b) l ∧ Upper (increment P a b) u ∧
    lt l (run t a b).score ∧ lt (run t a b).score u := by
  have h := reuse_sound ((valid_spine s x y).mpr d) (k:=k) (by rw [run_spine]; exact ok) m
  rw [run_spine] at h
  exact ⟨(valid_spine _ _ _).mp h.1,h.2⟩

#print axioms prepend_append
#print axioms flatten
#print axioms rotate
#print axioms run_spine
#print axioms valid_spine
#print axioms reshape
#print axioms reuse_spine

section
open MovingWindow (atom)
private def c (n : Int) := Tree.cell (atom n) (atom n) (atom n)
private def old := Tree.fork (atom 2) (.fork (atom 1) (c 1) (c 2)) (c 3)
private def fresh (x y : Int) := Tree.fork ⟨2,2,positive 1⟩ (c 1) (.fork (atom 2) (c x) (c y))
-- On [0,3], all three totals agree even after swapping two leaves.
-- This is not enough to transfer the evidence for the local cells.
#eval (matchTree old (fresh 2 3), matchSpine old (fresh 2 3), matchSpine old (fresh 3 2),
  matchPair (run old (atom 0) (atom 3)).score (run (fresh 3 2) (atom 0) (atom 3)).score)
end
end GaugeReplay
