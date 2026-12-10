import Std

/- Confirm one explicit moment-null velocity through degree five. Edge integration
and the continuous Hausdorff argument are proved separately on paper. -/
namespace ProofBridge1300
abbrev P := Int × Int
def six : List P := [(0,0),(5,0),(9,2),(8,4),(3,4),(-1,2)]
def velocity : List P := [(-6,2),(-9,-2),(-3,-4),(6,-2),(9,2),(3,4)]
def normals : List P := [(0,1),(-1,0),(-1,2),(-2,-1)]
def prod (u v : P) : Int := u.1*v.1 + u.2*v.2
def coeff : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | i+1, j+1 => coeff i j + coeff i (j+1)
def derivative840 (n : P) (k : Nat) : Int :=
  ((List.range 6).map fun i =>
    let j := (i+1)%6
    let p := six[i]?.getD (0,0)
    let q := six[j]?.getD (0,0)
    let hp := velocity[i]?.getD (0,0)
    let hq := velocity[j]?.getD (0,0)
    let normal := (q.2-p.2,p.1-q.1)
    let a := prod n p
    let d := prod n q - a
    ((List.range (k+1)).map fun l =>
      let c : Int := coeff k l
      let m := c*a^(k-l)*d^l
      let w0 : Int := 840 / ((l+1)*(l+2))
      let w1 : Int := 840 / (l+2)
      m * (w0*prod normal hp + w1*prod normal hq)).sum).sum
theorem six_fixture_degree5_null :
    normals.all (fun n => (List.range 6).all fun k => derivative840 n k == 0) = true :=
  by decide
theorem six_fixture_degree6_visible :
    normals.any (fun n => derivative840 n 6 != 0) = true := by decide
end ProofBridge1300

#print axioms ProofBridge1300.six_fixture_degree5_null
#print axioms ProofBridge1300.six_fixture_degree6_visible

