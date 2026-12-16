import K7Q3
namespace BlindK7Q3
def join (x : Word) : Word → Word
| .Z => x
| .S y => .S (join x y)
def value : Term → Word
| .Z => .Z
| .S t => .S (value t)
| .A t u => join (value t) (value u)
theorem copy (x y) : C x y (join x y) := by
  induction y with
  | Z => exact .c0 _
  | S _ ih => exact .cs ih
theorem eval (t) : V t (value t) := by
  induction t with
  | Z => exact .vz
  | S _ h => exact .vs h
  | A _ _ h k => exact .va h k (copy _ _)
theorem uniqueC {x y w} (p : C x y w) : join x y = w := by
  induction p with
  | c0 => rfl
  | cs _ h => exact congrArg Word.S h
theorem uniqueV {t w} (p : V t w) : value t = w := by
  induction p with
  | vz => rfl
  | vs _ h => exact congrArg Word.S h
  | va _ _ p h k => rw [value,h,k]; exact uniqueC p
theorem classify (t u) : J t u ↔ value t = value u := by
  constructor
  · rintro ⟨p,q⟩
    exact (uniqueV p).trans (uniqueV q).symm
  · intro h
    exact .eq (eval t) (h.symm ▸ eval u : V u (value t))
theorem joinAssoc (x y z) : join (join x y) z = join x (join y z) := by
  induction z with
  | Z => rfl
  | S _ ih => exact congrArg Word.S ih
theorem assoc (a b c) : J (.A (.A a b) c) (.A a (.A b c)) :=
  (classify _ _).mpr (joinAssoc (value a) (value b) (value c))
#check assoc
#print axioms assoc
#print axioms classify
end BlindK7Q3
