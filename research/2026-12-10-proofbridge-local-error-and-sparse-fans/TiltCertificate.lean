import Std
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

namespace TiltCertificate
abbrev Poly := List Int
def coeff (p : Poly) (j : Nat) : Int := p[j]?.getD 0
def add (p q : Poly) : Poly := (List.range 5).map (fun j => coeff p j + coeff q j)
def scale (a : Int) (p : Poly) : Poly := p.map (a * ·)
def mul (p q : Poly) : Poly :=
  (List.range 5).map (fun j => ((List.range (j+1)).map (fun i => coeff p i * coeff q (j-i))).sum)

def fixedMatrix : List (List Poly) :=
  [[[1,1],[0,-1],[-1],[0,-2]],[[0,-2],[2,2],[0,-1],[0,1]],
   [[1],[0,-2],[1,1],[0,1]],[[0,-1],[0,-1],[0,2],[2,2]]]
def perms : List (List Nat) := (List.range 4).flatMap (fun a =>
  (List.range 4).flatMap (fun b =>
    (List.range 4).flatMap (fun c =>
      (List.range 4).filterMap (fun d =>
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
        then some [a,b,c,d] else none))))
def inv (p : List Nat) : Nat :=
  (((List.range 4).flatMap (fun i => (List.range 4).filter (fun j =>
    i < j && p[i]?.getD 0 > p[j]?.getD 0)))).length
def terms : List Poly := perms.map (fun p =>
  let entry := fun i : Nat => (fixedMatrix[i]?.getD [])[p[i]?.getD 0]?.getD []
  scale (if inv p % 2 = 0 then 1 else -1)
    (mul (mul (entry 0) (entry 1)) (mul (entry 2) (entry 3))))
def detCoeff : Poly := terms.foldl add []
def rhs : Poly := scale 2 (mul (mul [-2,1] [-2,1]) (mul [1,2] [1,2]))
theorem det_coefficients : perms.length = 24 ∧ detCoeff = rhs ∧
    detCoeff = [8,24,2,-24,8] := by decide
def rowAction : List Poly := (List.range 4).map (fun j =>
  let col := fun i : Nat => (fixedMatrix[i]?.getD [])[j]?.getD []
  add (add (scale 2 (col 0)) (col 1)) (col 3))
theorem row_certificate :
    rowAction = [[2,-1,0,0,0],[2,-1,0,0,0],[-2,1,0,0,0],[2,-1,0,0,0]] := by decide

#print axioms det_coefficients
#print axioms row_certificate
def pairings : List (List Nat) :=
  [[0,1,2,3,4,5,6,7],[6,7,3,2,5,4,0,1],
   [2,6,7,4,3,0,1,5],[3,0,1,5,2,6,7,4]]
def normals : List (Poly × Poly) :=
  [([1],[]),([],[1]),([-1],[2]),([0,1],[1])]
def multipliersTwice : List (List Poly) :=
  [[[0,-4],[0,-1],[0,2],[0,-3]],
   [[0,-2],[2,-4],[-4,-2],[2]],
   [[],[0,1],[0,2],[0,-1]],
   [[4],[2],[],[2]]]
def pairedCoeff (j i k : Nat) : Poly :=
  let v := normals[j]?.getD ([],[])
  let slope := if k%2 = 0 then v.1 else v.2
  let g := (pairings[j]?.getD [])[i]?.getD 0
  let gbase := if g<4 then g else 7-g
  if k < 8 then (if k/2 = i then slope else [])
  else if (k-8)/2 = gbase then scale (if g<4 then -1 else 1) slope else []
def weightedTerm (j i k : Nat) : Poly :=
  mul ((multipliersTwice[j]?.getD [])[i]?.getD []) (pairedCoeff j i k)
def rawLhs : List Poly :=
  (List.range 16).map (fun k =>
    ((List.range 4).flatMap (fun j => (List.range 4).map (fun i =>
      weightedTerm j i k))).foldl add [])
def rawRhs : List Poly :=
  (List.range 16).map (fun k =>
    if k=1 ∨ k=3 ∨ k=7 then [4,-2,0,0,0]
    else if k=5 then [-4,2,0,0,0] else [0,0,0,0,0])

theorem direct_multiplier_certificate : rawLhs = rawRhs := by decide

#print axioms direct_multiplier_certificate
end TiltCertificate
