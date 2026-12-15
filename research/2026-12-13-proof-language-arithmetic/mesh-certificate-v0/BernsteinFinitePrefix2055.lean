import BernsteinRecursiveGeneric2040
set_option autoImplicit false
namespace CoefficientPole.BernsteinFinitePrefix
open BernsteinGeneric2035 (eval check)
open BernsteinSplitGeneric2040 (left right reverse)

def material (d : Nat) (c : Nat → Int) : List Int := (List.range (d+1)).map c
def look (cs : List Int) (i : Nat) : Int := cs[i]?.getD 0

theorem read {d i : Nat} (c : Nat → Int) (I : i≤d) :
    look (material d c) i = c i := by
  have L : i<d+1 := by omega
  simp [look,material,List.getElem?_range,L]

theorem size (d : Nat) (c : Nat → Int) : (material d c).length = d+1 := by
  simp [material]

theorem left_congr {d : Nat} {c e : Nat → Int} (H : ∀ i, i≤d → c i=e i) {i : Nat}
    (I : i≤d) : left d c i=left d e i := by
  unfold left
  rw [BernsteinGeneric2035.congr 1 1 i (fun j J => H j (Nat.le_trans J I))]

theorem reverse_congr {d : Nat} {c e : Nat → Int} (H : ∀ i, i≤d → c i=e i) (i : Nat) :
    reverse d c i=reverse d e i :=
  H (d-i) (Nat.sub_le _ _)

theorem right_congr {d : Nat} {c e : Nat → Int} (H : ∀ i, i≤d → c i=e i) (i : Nat) :
    right d c i=right d e i := by
  unfold right reverse
  exact left_congr (fun j _ => reverse_congr H j) (Nat.sub_le _ _)

theorem left_read {d i : Nat} (c : Nat → Int) (I : i≤d) :
    look (material d (left d (look (material d c)))) i = left d c i := by
  rw [read _ I]
  exact left_congr (fun j J => read c J) I

theorem right_read {d i : Nat} (c : Nat → Int) (I : i≤d) :
    look (material d (right d (look (material d c)))) i = right d c i := by
  rw [read _ I]
  exact right_congr (fun j J => read c J) i

#print axioms read
#print axioms left_congr
#print axioms right_congr
#print axioms left_read
#print axioms right_read
end CoefficientPole.BernsteinFinitePrefix
