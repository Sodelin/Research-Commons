import MasonPrimitiveUnique1445
set_option autoImplicit false
namespace CoefficientPole.MasonPrimitiveCheck
open MasonPrimitiveUnique (Normal content)
open ListDegree (lastDegree last_exact coefficients)

def check (p : List Int) (terms : List (Nat×Int)) : Option (Normal p) :=
  match h : lastDegree p with
  | none => none
  | some n => if l : 0<coefficients p n then
      if t : p.length=n+1 then
        if e : content p terms=1 then
          some ⟨n,(last_exact _ _).mp h,l,t,terms,e⟩
        else none
      else none
    else none

theorem completeness {p : List Int} (P : Normal p) : check p P.terms = some P := by
  have e := (last_exact p P.n).mpr P.degree
  unfold check
  split
  · rename_i z
    cases z.symm.trans e
  · rename_i j h
    have eq := Option.some.inj (h.symm.trans e)
    subst j
    rw [dif_pos P.lead,dif_pos P.tight,dif_pos P.primitive]

theorem cross_stock_unique {p q : List Int} {x y : List (Nat×Int)}
    {P : Normal p} {Q : Normal q} (_left : check p x=some P) (_right : check q y=some Q)
    (R : MasonStripScale.Rel p q) : p=q :=
  MasonPrimitiveUnique.unique P Q R

#print axioms check
#print axioms completeness
#print axioms cross_stock_unique
end CoefficientPole.MasonPrimitiveCheck
