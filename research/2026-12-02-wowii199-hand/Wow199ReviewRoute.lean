import Lean
namespace Wow199
universe w
variable {V : Type w} {Adj : V → V → Prop}
-- Route a xs b records all vertices except initial a in xs (thus including b
-- when xs is nonempty). Every successive pair is adjacent.
inductive Route (Adj : V → V → Prop) : V → List V → V → Prop
  | nil (a) : Route Adj a [] a
  | cons {a x b xs} : Adj a x → Route Adj x xs b → Route Adj a (x :: xs) b

theorem Route.append {a b c : V} {xs ys : List V}
    (p : Route Adj a xs b) (q : Route Adj b ys c) :
    Route Adj a (xs ++ ys) c := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem routeBlockAppend {a b c d : V} {xs ys : List V}
    (p : Route Adj a xs b) (q : Route Adj c ys d) (edge : Adj b c)
    (np : (a :: xs).Nodup) (nq : (c :: ys).Nodup)
    (apart : ∀ x ∈ a :: xs, ∀ y ∈ c :: ys, x ≠ y) :
    Route Adj a (xs ++ c :: ys) d ∧
      ((a :: xs) ++ (c :: ys)).Nodup ∧
      (∀ x, x ∈ (a :: xs) ++ (c :: ys) ↔ x ∈ a :: xs ∨ x ∈ c :: ys) :=
  ⟨p.append (.cons edge q), List.nodup_append.mpr ⟨np,nq,apart⟩, fun _ => List.mem_append⟩

-- Exact same-clique shape Pu — u — C — v — Pv; Pu is already oriented
-- toward its u-anchor, Pv away from its v-anchor.
theorem sameCliqueAssembly {a b c d e f u v : V} {xs ys zs : List V}
    (Pu : Route Adj a xs b) (C : Route Adj c ys d) (Pv : Route Adj e zs f)
    (bu : Adj b u) (uc : Adj u c) (dv : Adj d v) (ve : Adj v e)
    (nPu : (a :: xs).Nodup)
    (nC : (u :: c :: ys).Nodup)
    (nPv : (v :: e :: zs).Nodup)
    (apart1 : ∀ x ∈ a :: xs, ∀ y ∈ u :: c :: ys, x ≠ y)
    (apart2 : ∀ x ∈ (a :: xs) ++ (u :: c :: ys), ∀ y ∈ v :: e :: zs, x ≠ y)
    (cover : ∀ x : V, x ∈ a :: xs ∨ x ∈ u :: c :: ys ∨ x ∈ v :: e :: zs) :
    ∃ tail : List V, Route Adj a tail f ∧ (a :: tail).Nodup ∧ ∀ x : V, x ∈ a :: tail := by
  have p1 := routeBlockAppend Pu (.cons uc C) bu nPu nC apart1
  have p2 := routeBlockAppend p1.1 (.cons ve Pv) dv p1.2.1 nPv apart2
  refine ⟨_, p2.1, p2.2.1, ?_⟩
  intro x
  rcases cover x with h | h | h
  · exact (p2.2.2 x).mpr (Or.inl ((p1.2.2 x).mpr (Or.inl h)))
  · exact (p2.2.2 x).mpr (Or.inl ((p1.2.2 x).mpr (Or.inr h)))
  · exact (p2.2.2 x).mpr (Or.inr h)
end Wow199
#print axioms Wow199.Route.append
#print axioms Wow199.routeBlockAppend
#print axioms Wow199.sameCliqueAssembly
