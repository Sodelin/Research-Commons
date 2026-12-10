import Std
namespace QuadTangent
abbrev P := Int × Int
def det (a b : P) : Int := a.1*b.2 - a.2*b.1
def plus (a b : P) : P := (a.1+b.1,a.2+b.2)
def minus (a b : P) : P := (a.1-b.1,a.2-b.2)
theorem side_diagonal_det (a b : P) :
    det a (plus a b)=det a b ∧
    det (minus a b) b=det a b ∧
    det (plus a b) b=det a b ∧
    det a (minus a b)= -det a b := by
  unfold det plus minus
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm]
  omega

/-- The harmonic cross-ratio identity with denominators not divided out. -/
theorem harmonic_identity (a b : P) :
    det a (plus a b)*det (minus a b) b =
      -(det (plus a b) b*det a (minus a b)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := side_diagonal_det a b
  rw [h₁,h₂,h₃,h₄,Int.mul_neg,Int.neg_neg]

/-- In a four-cycle with at most two marked vertices, a marked vertex has
    an unmarked neighbor.  The four entries denote the four vertices. -/
def canPeel (q : List Bool) : Bool :=
  (List.range 4).all (fun i =>
    !(q[i]?.getD false) ||
      !(q[(i+1)%4]?.getD false) || !(q[(i+3)%4]?.getD false))
def allMasks : List (List Bool) :=
  [false,true].flatMap (fun a =>
    [false,true].flatMap (fun b =>
      [false,true].flatMap (fun c => [false,true].map (fun d => [a,b,c,d]))))
theorem four_cycle_peels :
    (allMasks.filter (fun b => (b.filter id).length≤2)).all canPeel = true := by decide

#print axioms harmonic_identity
#print axioms four_cycle_peels
end QuadTangent
