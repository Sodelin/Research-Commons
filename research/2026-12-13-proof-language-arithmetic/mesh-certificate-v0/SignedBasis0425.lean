import Init
set_option autoImplicit false

namespace SignedBasis0425
/-- A sign is a formal swap, not a number or a scalar. -/
inductive Sign where
  | plain | flipped
  deriving DecidableEq

def Sign.flip : Sign → Sign
  | .plain => .flipped
  | .flipped => .plain

def Sign.act : Sign → Sign → Sign
  | .plain, t => t
  | .flipped, t => t.flip

inductive Q where
  | unit | i | j | k
  deriving DecidableEq

abbrev H := Sign × Q

def qTable : Q → Q → H
  | .unit, t => (.plain,t)
  | t, .unit => (.plain,t)
  | .i, .i | .j, .j | .k, .k => (.flipped,.unit)
  | .i, .j => (.plain,.k)
  | .j, .k => (.plain,.i)
  | .k, .i => (.plain,.j)
  | .j, .i => (.flipped,.k)
  | .k, .j => (.flipped,.i)
  | .i, .k => (.flipped,.j)

def mul (x y : H) : H :=
  let (s,v) := qTable x.2 y.2
  (x.1.act (y.1.act s),v)

def invFlip (x : H) : H := (x.1.flip,x.2)
def conj (x : H) : H :=
  match x.2 with
  | .unit => x
  | _ => invFlip x

def qUnit : H := (.plain,.unit)
def qi : H := (.plain,.i)
def qj : H := (.plain,.j)
def qk : H := (.plain,.k)

theorem qUnit_laws (a : H) : mul qUnit a = a ∧ mul a qUnit = a := by
  rcases a with ⟨s,q⟩
  cases s <;> cases q <;> exact ⟨rfl,rfl⟩

theorem qAssoc (a b c : H) : mul (mul a b) c = mul a (mul b c) := by
  rcases a with ⟨sa,qa⟩
  rcases b with ⟨sb,qb⟩
  rcases c with ⟨sc,qc⟩
  cases sa <;> cases sb <;> cases sc <;> cases qa <;> cases qb <;> cases qc <;> rfl

theorem qInverse (a : H) : mul (conj a) a = qUnit ∧ mul a (conj a) = qUnit := by
  rcases a with ⟨s,q⟩
  cases s <;> cases q <;> exact ⟨rfl,rfl⟩

theorem qDistinct : mul qi qj = qk ∧ mul qj qi = invFlip qk ∧ qk ≠ invFlip qk := by decide

/-- Doubling one basis into two disjoint copies. This is a table of
    signed units, not an algebra of general linear combinations. -/
abbrev O := H ⊕ H

def om : O → O → O
  | .inl a, .inl b => .inl (mul a b)
  | .inl a, .inr d => .inr (mul d a)
  | .inr b, .inl c => .inr (mul b (conj c))
  | .inr b, .inr d => .inl (invFlip (mul (conj d) b))

def oi : O := .inl qi
def oj : O := .inl qj
def ol : O := .inr qUnit

theorem oDistinct :
    om (om oi oj) ol = .inr qk ∧
    om oi (om oj ol) = .inr (invFlip qk) ∧
    om (om oi oj) ol ≠ om oi (om oj ol) := by decide

#print axioms qUnit_laws
#print axioms qAssoc
#print axioms qInverse
#print axioms qDistinct
#print axioms oDistinct
end SignedBasis0425
