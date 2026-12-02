import Lean
namespace Wow199
variable {V : Type} (A : V → V → Prop) (D : V → Prop)
def portP4 (u : V) : Prop :=
  ∀ p x y, D p → D x → D y →
    A u p → A p x → A x y → ¬ A u x → ¬ A u y → ¬ A p y →
    p ≠ x → p ≠ y → x ≠ y → False
def leafClaw (u : V) : Prop :=
  ∀ p x y, D p → D x → D y →
    A u p → A p x → A p y → ¬ A u x → ¬ A u y → ¬ A x y →
    p ≠ x → p ≠ y → x ≠ y → False
def forbiddenP5 (c u : V) : Prop :=
  ∀ p x y, A c u → A u p → A p x → A x y →
    ¬ A c p → ¬ A c x → ¬ A c y → ¬ A u x → ¬ A u y → ¬ A p y →
    c ≠ u → c ≠ p → c ≠ x → c ≠ y → u ≠ p → u ≠ x → u ≠ y →
    p ≠ x → p ≠ y → x ≠ y → False
def forbiddenFork (c u : V) : Prop :=
  ∀ p x y, A c u → A u p → A p x → A p y →
    ¬ A c p → ¬ A c x → ¬ A c y → ¬ A u x → ¬ A u y → ¬ A x y →
    c ≠ u → c ≠ p → c ≠ x → c ≠ y → u ≠ p → u ≠ x → u ≠ y →
    p ≠ x → p ≠ y → x ≠ y → False
theorem outside_port_exclusion {c u : V} (hc : ¬ D c) (hu : ¬ D u)
    (hcu : A c u) (hcu' : c ≠ u) (outside : ∀ z, D z → ¬ A c z)
    (noP5 : forbiddenP5 A c u) (noFork : forbiddenFork A c u) :
    portP4 A D u ∧ leafClaw A D u := by
  have distinct (a : V) (ha : ¬ D a) (b : V) (hb : D b) : a ≠ b :=
    fun e => ha (e.symm ▸ hb)
  constructor
  · intro p x y dp dx dy up px xy ux uy py nepx nepy nexy
    exact noP5 p x y hcu up px xy (outside p dp) (outside x dx) (outside y dy)
      ux uy py hcu' (distinct c hc p dp) (distinct c hc x dx) (distinct c hc y dy)
      (distinct u hu p dp) (distinct u hu x dx) (distinct u hu y dy) nepx nepy nexy
  · intro p x y dp dx dy up px py ux uy xy nepx nepy nexy
    exact noFork p x y hcu up px py (outside p dp) (outside x dx) (outside y dy)
      ux uy xy hcu' (distinct c hc p dp) (distinct c hc x dx) (distinct c hc y dy)
      (distinct u hu p dp) (distinct u hu x dx) (distinct u hu y dy) nepx nepy nexy
theorem uniform_port_neighbors (symm : ∀ {a b}, A a b → A b a)
    {u p x y : V} (noP4 : portP4 A D u)
    (dp : D p) (dx : D x) (dy : D y) (up : A u p) (xy : A x y)
    (ux : ¬ A u x) (uy : ¬ A u y) (npx : p ≠ x) (npy : p ≠ y) (nxy : x ≠ y) :
    A p x ↔ A p y := by
  constructor
  · intro px
    exact Classical.byContradiction (fun py => noP4 p x y dp dx dy up px xy ux uy py npx npy nxy)
  · intro py
    exact Classical.byContradiction (fun px => noP4 p y x dp dy dx up py (symm xy) uy ux px npy npx (Ne.symm nxy))
theorem disjoint_port_attachments {u p x y : V} (noClaw : leafClaw A D u)
    (dp : D p) (dx : D x) (dy : D y) (up : A u p)
    (ux : ¬ A u x) (uy : ¬ A u y) (xy : ¬ A x y) (npx : p ≠ x) (npy : p ≠ y) (nxy : x ≠ y) :
    ¬ (A p x ∧ A p y) :=
  fun h => noClaw p x y dp dx dy up h.1 h.2 ux uy xy npx npy nxy
end Wow199
#print axioms Wow199.outside_port_exclusion
#print axioms Wow199.uniform_port_neighbors
#print axioms Wow199.disjoint_port_attachments
