import Init

namespace LocalArithmetic

/-- An operation among phrases, with a realization in a carrier.
    The carrier has no assumed arithmetic operations. -/
def Covered {C A : Type} (names : C → A → Prop) (a : A) : Prop :=
  ∃ c, names c a

def Lift {C A : Type} (names : C → A → Prop) (op : C → C → C → Prop)
    (a b out : A) : Prop :=
  ∃ x y z, names x a ∧ names y b ∧ op x y z ∧ names z out

/-- Only four supplied derivations, no carrier induction or constructors. -/
theorem totalForCovered {C A : Type} (names : C → A → Prop) (op : C → C → C → Prop)
    (realize : ∀ c, ∃ a, names c a)
    (produce : ∀ x y, ∃ z, op x y z)
    {a b : A} (ha : Covered names a) (hb : Covered names b) :
    ∃ out, Covered names out ∧ Lift names op a b out := by
  rcases ha with ⟨x,hx⟩
  rcases hb with ⟨y,hy⟩
  rcases produce x y with ⟨z,hz⟩
  rcases realize z with ⟨out,ho⟩
  exact ⟨out, ⟨z,ho⟩, ⟨x,y,z,hx,hy,hz,ho⟩⟩

/-- A test of one fixed anchor suffices to detect exactly the coverage
    required of inputs on a proposed arithmetic domain. -/
theorem anchorDetectsCoverage {C A : Type} (names : C → A → Prop)
    (op : C → C → C → Prop) (D : A → Prop) {anchor : A}
    (ha : Covered names anchor)
    (realize : ∀ c, ∃ a, names c a) (produce : ∀ x y, ∃ z, op x y z) :
    (∀ a, D a → ∃ out, Lift names op a anchor out) ↔
      (∀ a, D a → Covered names a) := by
  constructor
  · intro tests a hd
    obtain ⟨out,x,_,_,hx,_,_,_⟩ := tests a hd
    exact ⟨x,hx⟩
  · intro cov a hd
    obtain ⟨out,_,h⟩ := totalForCovered names op realize produce (cov a hd) ha
    exact ⟨out,h⟩

/-- When names reflect equality of inputs back to equality of phrases,
    output uniqueness descends from phrase uniqueness. Not needed for
    existence, and not silently assumed. -/
theorem singleValued {C A : Type} (names : C → A → Prop) (op : C → C → C → Prop)
    (faithful : ∀ {x y a}, names x a → names y a → x = y)
    (functional : ∀ {x a b}, names x a → names x b → a = b)
    (det : ∀ {x y z z'}, op x y z → op x y z' → z = z')
    {a b out out' : A} (h : Lift names op a b out) (h' : Lift names op a b out') :
    out = out' := by
  rcases h with ⟨x,y,z,hx,hy,hz,ho⟩
  rcases h' with ⟨x',y',z',hx',hy',hz',ho'⟩
  cases faithful hx hx'
  cases faithful hy hy'
  cases det hz hz'
  exact functional ho ho'

#print axioms totalForCovered
#print axioms anchorDetectsCoverage
#print axioms singleValued
end LocalArithmetic
