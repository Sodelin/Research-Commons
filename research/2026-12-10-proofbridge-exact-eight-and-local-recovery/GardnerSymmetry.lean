import Std

namespace GardnerSymmetry

abbrev P := Int × Int
abbrev M := Int × Int × Int × Int
def normals : List P := [(1,0),(0,1),(1,1),(1,5)]
def weights : List (M × List Nat × List Int) :=
  [((0,1,5,0),[1,0,3,2],[5,1,1,5]),
   ((-5,1,-5,5),[2,3,0,1],[-5,1,-4,20]),
   ((1,-1,5,-1),[3,2,1,0],[1,-1,4,-4])]

def mv : M → P → P
  | (a,b,c,d),(x,y) => (a*x+b*y,c*x+d*y)
def times (k : Int) (p : P) : P := (k*p.1,k*p.2)
def det : M → Int
  | (a,b,c,d) => a*d-b*c

def equiv (w : M × List Nat × List Int) : Bool :=
  (det w.1 != 0) && (List.range 4).all (fun i =>
    let k := w.2.2[i]?.getD 0
    let j := w.2.1[i]?.getD 0
    (k != 0) && (mv w.1 (normals[i]?.getD (0,0)) ==
      times k (normals[j]?.getD (0,0))))

theorem klein_four_covectors :
    weights.all equiv = true ∧ weights.map (fun w => det w.1) = [-5,-20,4] := by decide

theorem prime_1009_trial :
    (List.range 31).all (fun i => 1009 % (i+2) != 0) = true := by decide

#print axioms klein_four_covectors
#print axioms prime_1009_trial
end GardnerSymmetry
