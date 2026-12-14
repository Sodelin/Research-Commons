import Init
set_option autoImplicit false
namespace PointedTest
universe u

inductive Result {I : Type u} (agrees : I → Bool) (xs : List I) : Type u
  | all : (∀ i, i∈xs → agrees i=true) → Result agrees xs
  | fail : (i : I) → i∈xs → agrees i=false → Result agrees xs

def scan {I : Type u} (agrees : I → Bool) : (xs : List I) → Result agrees xs
  | [] => .all (fun _ h => False.elim (List.not_mem_nil h))
  | a::as =>
    match h : agrees a with
    | false => .fail a (List.mem_cons_self ..) h
    | true =>
      match scan agrees as with
      | .fail j hj h' => .fail j (List.mem_cons_of_mem _ hj) h'
      | .all k => .all (fun j hj =>
        (List.mem_cons.mp hj).elim (fun e => e.symm ▸ h) (k j))

-- A supply of an exhaustive list is separate from the negation.
def point_of_exclusion {I : Type u} (agrees : I → Bool) (xs : List I)
    (complete : ∀ i, i∈xs) (excluded : ¬∀ i, agrees i=true) :
    {i : I // agrees i=false} :=
  match scan agrees xs with
  | .all h => False.elim (excluded (fun i => h i (complete i)))
  | .fail i _ h => ⟨i,h⟩

#print axioms scan
#print axioms point_of_exclusion
end PointedTest
