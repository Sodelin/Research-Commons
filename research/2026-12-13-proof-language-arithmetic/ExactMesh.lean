import Init

namespace ExactMesh

def span : List Nat → Nat
  | [] => 0
  | h::hs => h + span hs

def area2 : Nat → List Nat → Nat
  | _, [] => 0
  | x, h::hs => 2*x*h + area2 (x+h) hs

def defect : List Nat → Nat
  | [] => 0
  | h::hs => h*h + defect hs

theorem exact_square_telescoping (x : Nat) (hs : List Nat) :
    (x+span hs)*(x+span hs) = x*x + area2 x hs + defect hs := by
  induction hs generalizing x with
  | nil => simp [span,area2,defect]
  | cons h hs ih =>
    simp only [span,area2,defect]
    rw [← Nat.add_assoc, ih (x+h)]
    rw [Nat.add_mul, Nat.mul_add x, Nat.mul_add h, Nat.two_mul, Nat.add_mul]
    rw [Nat.mul_comm h x]
    omega

theorem defect_le (H : Nat) (hs : List Nat) (cap : ∀ h, h ∈ hs → h ≤ H) :
    defect hs ≤ H*span hs := by
  induction hs with
  | nil => simp [span,defect]
  | cons h hs ih =>
    simp only [span,defect,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right h (cap h (by simp)))
      (ih (fun k hk => cap k (by simp [hk])))

theorem from_zero (N H : Nat) (hs : List Nat) (total : span hs = N)
    (cap : ∀ h, h ∈ hs → h ≤ H) :
    area2 0 hs ≤ N*N ∧ N*N ≤ area2 0 hs + H*N := by
  have eq := exact_square_telescoping 0 hs
  simp only [total,Nat.zero_add,Nat.zero_mul] at eq
  have hb := defect_le H hs cap
  rw [total] at hb
  constructor
  · rw [eq]
    exact Nat.le_add_right _ _
  · rw [eq]
    exact Nat.add_le_add_left hb _

end ExactMesh

#print axioms ExactMesh.exact_square_telescoping
#print axioms ExactMesh.defect_le
#print axioms ExactMesh.from_zero
