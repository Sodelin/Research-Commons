import Slit
namespace Bench63
open Slit

def A : Pt := (-1,1)
def B : Pt := (-1,-1)
def tri : Nat → Pt
  | 1 => A
  | 2 => B
  | _ => E
def rev : Nat → Pt
  | 1 => B
  | 2 => A
  | _ => E

-- Incorrect: exclude all contacts at height zero.
def strictHit (a b : Pt) : Int :=
  if 0<a.2 ∧ b.2<0 ∧ 0<horizontal a b then -1 else
  if a.2<0 ∧ 0<b.2 ∧ 0<horizontal b a then 1 else 0

theorem discriminant :
    tri 3=tri 0 ∧ rev 3=rev 0 ∧
    (∀ i, i<3 → Edge (tri i) (tri (i+1)) ∧ Edge (rev i) (rev (i+1))) ∧
    path hit tri 3 = 1 ∧ path hit rev 3 = -1 ∧
    path strictHit tri 3 = 0 ∧ path strictHit rev 3 = 0 := by
  refine ⟨rfl,rfl,?_,by decide,by decide,by decide,by decide⟩
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl | rfl | rfl
  · exact ⟨⟨1,2,by decide,by decide⟩,⟨1,-2,by decide,by decide⟩⟩
  · exact ⟨⟨-1,0,by decide,by decide⟩,⟨-1,0,by decide,by decide⟩⟩
  · exact ⟨⟨1,-2,by decide,by decide⟩,⟨1,2,by decide,by decide⟩⟩

theorem minimal (x : Nat → Pt) (m : Nat) (h : m < 3) (c : x m = x 0) :
    path hit x m = 0 := by
  have h' : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases h' with rfl | rfl | rfl
  · rfl
  · simp only [path,c,hit]; split <;> simp_all
  · simp only [path,c,hit]
    by_cases h0 : 0 ≤ (x 0).2 <;> by_cases h1 : 0 ≤ (x 1).2 <;>
      simp [h0,h1] <;> split <;> omega
#print axioms discriminant
#print axioms minimal
end Bench63
