import Init

namespace GuardedEffect

/-- For a resource script, keep starting stock needed and signed change.
    Initial stock and every intermediate stock must remain nonnegative
    for the scripts built from atom and empty. -/
structure Summary where
  need : Int
  net : Int
  deriving Repr, DecidableEq

def Summary.run (q : Summary) (s : Int) : Option Int :=
  if q.need ≤ s then some (s+q.net) else none

def empty : Summary := ⟨0,0⟩
def atom (change : Int) : Summary := ⟨max 0 (-change),change⟩

def join (a b : Summary) : Summary :=
  ⟨max a.need (b.need-a.net), a.net+b.net⟩

theorem join_meaning (a b : Summary) (s : Int) :
    (join a b).run s = (a.run s).bind b.run := by
  by_cases ha : a.need ≤ s <;> by_cases hb : b.need ≤ s+a.net
  · have hj : max a.need (b.need-a.net) ≤ s := Int.max_le.mpr ⟨ha,by omega⟩
    simp [Summary.run,join,ha,hb,hj,Int.add_assoc]
  · have hj : ¬max a.need (b.need-a.net) ≤ s := by
      intro h; have hh := (Int.max_le.mp h).2; omega
    simp [Summary.run,join,ha,hb,hj]
  · have hj : ¬max a.need (b.need-a.net) ≤ s := fun h => ha ((Int.max_le.mp h).1)
    simp [Summary.run,join,ha,hj]
  · have hj : ¬max a.need (b.need-a.net) ≤ s := fun h => ha ((Int.max_le.mp h).1)
    simp [Summary.run,join,ha,hj]

def raw : List Int → Int → Option Int
  | [], s => if 0 ≤ s then some s else none
  | d::ds, s => if 0 ≤ s ∧ 0 ≤ s+d then raw ds (s+d) else none

def compile : List Int → Summary
  | [] => empty
  | d::ds => join (atom d) (compile ds)

theorem compile_exact (steps : List Int) (s : Int) :
    (compile steps).run s = raw steps s := by
  induction steps generalizing s with
  | nil => simp [compile,raw,empty,Summary.run]
  | cons a as ih =>
    have cond : max 0 (-a) ≤ s ↔ 0≤s ∧ 0≤s+a := by
      constructor
      · intro h
        have e := Int.max_le.mp h
        exact ⟨e.1,by have t := e.2; omega⟩
      · intro h
        exact Int.max_le.mpr ⟨h.1,by have t := h.2; omega⟩
    rw [compile,join_meaning]
    change (if max 0 (-a) ≤ s then some (s+a) else none).bind (compile as).run =
      (if 0 ≤ s ∧ 0 ≤ s+a then raw as (s+a) else none)
    by_cases hs : 0 ≤ s ∧ 0 ≤ s+a
    · rw [if_pos ((cond).mpr hs),if_pos hs]
      exact ih (s+a)
    · rw [if_neg (fun ha => hs (cond.mp ha)),if_neg hs]
      rfl

/-- Two summaries cannot be confused by a verifier that can vary the
    initial stock and see either failure or the exact final stock. -/
theorem behavior_exact (a b : Summary) :
    (∀ s, a.run s = b.run s) ↔ a = b := by
  constructor
  · intro h
    have ab : b.need ≤ a.need := by
      by_cases hh : b.need ≤ a.need
      · exact hh
      · have he := h a.need
        simp [Summary.run,hh] at he
    have ba : a.need ≤ b.need := by
      by_cases hh : a.need ≤ b.need
      · exact hh
      · have he := h b.need
        simp [Summary.run,hh] at he
    have hn : a.need = b.need := Int.le_antisymm ba ab
    have he := h a.need
    simp [Summary.run,ab] at he
    have hd : a.net=b.net := by omega
    cases a; cases b
    congr
  · intro h
    subst b
    intro s
    rfl

theorem order_matters :
    compile [3,-5] = ⟨2,-2⟩ ∧ compile [-5,3] = ⟨5,-2⟩ := by decide

#print axioms join_meaning
#print axioms compile_exact
#print axioms behavior_exact
#print axioms order_matters
end GuardedEffect
