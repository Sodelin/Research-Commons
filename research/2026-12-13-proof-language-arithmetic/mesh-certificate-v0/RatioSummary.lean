import RatioMask
set_option autoImplicit false
namespace RawRatio
open ModulusZone (Value)
open GaugeReplay (matchPair)
open MovingWindow (atom)

-- Five possible observations, independent of interior length and shape.
inductive Summary where
  | empty | nonzero | zeroOnly | drop | blocked
  deriving Repr

def allows : Summary → Bool → Bool → Bool
  | .empty, x, y => !x || y
  | .nonzero, x, _ => !x
  | .zeroOnly, _, y => y
  | .drop, x, y => !x && y
  | .blocked, _, _ => false

def pack (a b c : Bool) : Summary :=
  if b then
    if a then (if c then .empty else .nonzero)
    else (if c then .zeroOnly else .drop)
  else .blocked

def join (s : Summary) (m : Bool) (t : Summary) : Summary :=
  pack (allows s false m && allows t m false) (allows s false m && allows t m true)
    (allows s true m && allows t m true)

def summarize : Mask → Summary
  | .leaf => .empty
  | .via e L R => join (summarize L) e (summarize R)

theorem join_spec (s : Summary) (m : Bool) (t : Summary) (x y : Bool) :
    allows (join s m t) x y = (allows s x m && allows t m y) := by
  cases s <;> cases m <;> cases t <;> cases x <;> cases y <;> rfl

theorem summarize_spec (M : Mask) (x y : Bool) :
    allows (summarize M) x y = noRevival M x y := by
  induction M generalizing x y with
  | leaf => rfl
  | via e L R h g => rw [summarize,join_spec,h,g,noRevival]

def fast (s : Summary) (d w r : Value) :=
  allows s (bit d) (bit w) && matchPair (chain d r) w

theorem fast_iff (C : Circuit) (d w r : Value) :
    fast (summarize (erase C)) d w r=true ↔ Factors C d w r := by
  unfold fast
  rw [summarize_spec]
  exact verify_iff _ _ _ _

-- Three fixed endpoint queries separate all possible summaries. They
-- are not a finite approximation to the result; they distinguish classes.
theorem recognize (s : Summary) :
    pack (fast s (atom 1) (atom 1) (atom 1)) (fast s (atom 1) (atom 0) (atom 0))
      (fast s (atom 0) (atom 0) (atom 0)) = s := by cases s <;> rfl

theorem distinguish (s t : Summary)
    (e : ∀ d w r, fast s d w r=true ↔ fast t d w r=true) : s=t := by
  have h (d w r : Value) : fast s d w r=fast t d w r := by
    have q := e d w r
    revert q
    cases fast s d w r <;> cases fast t d w r <;> intro q
    · rfl
    · exact q.mpr rfl
    · exact (q.mp rfl).symm
    · rfl
  have q := recognize s
  rw [h,h,h,recognize] at q
  exact q.symm

theorem minimal (C D : Circuit) :
    summarize (erase C) = summarize (erase D) ↔
    ∀ d w r, Factors C d w r ↔ Factors D d w r := by
  constructor
  · intro e d w r
    apply (fast_iff C d w r).symm.trans
    rw [e]
    exact fast_iff _ _ _ _
  intro h
  apply distinguish
  exact fun d w r => (fast_iff C d w r).trans ((h d w r).trans (fast_iff D d w r).symm)

theorem realized (s : Summary) : ∃ C, summarize (erase C)=s := by
  cases s with
  | empty => exact ⟨.leaf,rfl⟩
  | nonzero => exact ⟨.via (atom 1) .leaf .leaf,rfl⟩
  | zeroOnly => exact ⟨.via (atom 0) .leaf .leaf,rfl⟩
  | drop => exact ⟨.via (atom 1) .leaf (.via (atom 0) .leaf .leaf),rfl⟩
  | blocked => exact ⟨.via (atom 0) .leaf (.via (atom 1) .leaf .leaf),rfl⟩

#print axioms join_spec
#print axioms summarize_spec
#print axioms fast_iff
#print axioms recognize
#print axioms distinguish
#print axioms minimal
#print axioms realized
end RawRatio
