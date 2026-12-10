import Std

/- Finite row identities. Orbit coverage and translation of the geometric
configuration into projection equalities are verified separately. -/
namespace ProofBridge1300
abbrev View := List (Nat × Nat)
abbrev Proof := Nat × List (Nat × Int)
abbrev Case := List View × (Nat × Nat) × List Proof
def certs : List Case := [
  ([[(1, 3), (2, 12), (4, 16), (8, 32), (16, 64)], [(1, 64), (6, 34), (8, 5), (16, 24)], [(1, 32), (2, 17), (4, 8), (8, 64), (16, 6)]], (0, 11), [(2, [(1, 2), (3, 1), (4, 1), (6, 2), (8, -1), (9, 2), (13, 1), (14, 1), (17, -1), (18, -1), (20, -2)]), (1, [(7, 1)])]),
  ([[(1, 3), (2, 12), (4, 16), (8, 32), (16, 64)], [(1, 24), (6, 34), (8, 64), (16, 5)], [(1, 64), (2, 17), (4, 8), (8, 6), (16, 32)]], (0, 5), [(1, [(0, 1)]), (2, [(0, -1), (1, 1), (2, -1), (3, 1), (4, 1), (7, 1), (8, 1), (9, -1), (10, 1), (13, 1), (14, -1), (16, 1), (17, -1), (18, -1), (19, -1), (20, 1)])]),
  ([[(1, 3), (2, 12), (4, 16), (8, 32), (16, 64)], [(1, 40), (2, 64), (4, 5), (24, 18)], [(1, 16), (2, 34), (4, 64), (8, 4), (16, 9)]], (0, 11), [(1, [(2, -1), (4, -1), (5, -1), (8, -1), (9, -1), (11, -1), (14, -1), (15, 1), (17, 1), (18, 1), (19, 1)]), (1, [(0, -1), (4, -1), (6, -1), (10, -1), (12, 1), (14, -1), (15, 1), (18, 1), (20, 1)])]),
  ([[(1, 3), (2, 12), (4, 16), (8, 32), (16, 64)], [(1, 72), (2, 34), (4, 5), (24, 16)], [(1, 16), (2, 65), (4, 40), (8, 4), (16, 2)]], (0, 5), [(1, [(0, 1)]), (1, [(0, -1), (2, -1), (4, -1), (5, -1), (10, -1), (12, -1), (14, -1), (15, 1), (16, 1), (19, 1), (20, 1)])]),
  ([[(1, 3), (2, 12), (4, 16), (8, 32), (16, 64)], [(1, 72), (2, 34), (4, 5), (24, 16)], [(1, 16), (2, 65), (4, 40), (8, 4), (16, 2)]], (0, 5), [(1, [(0, 1)]), (1, [(0, -1), (2, -1), (4, -1), (5, -1), (10, -1), (12, -1), (14, -1), (15, 1), (16, 1), (19, 1), (20, 1)])]),
  ([[(1, 3), (2, 12), (4, 16), (8, 32), (16, 64)], [(1, 72), (2, 34), (4, 5), (24, 16)], [(1, 16), (2, 65), (4, 40), (8, 2), (16, 4)]], (3, 6), [(1, [(0, -1), (3, -1), (4, -1), (7, -1), (9, -1), (11, -1), (14, -1), (15, 1), (16, 1), (18, 1), (20, 1)]), (1, [(0, 1), (3, 1), (4, 1), (7, 1), (9, 1), (11, 1), (14, 1), (15, -1), (16, -1), (18, -1)])]),
  ([[(1, 3), (2, 12), (4, 16), (8, 32), (16, 64)], [(1, 20), (2, 64), (4, 2), (8, 9), (16, 32)], [(1, 32), (2, 18), (4, 8), (8, 64), (16, 5)]], (1, 7), [(1, [(2, 1)]), (1, [(0, 1), (5, 1), (6, 1), (7, 1), (9, 1), (11, 1), (13, 1), (14, -1), (18, -1), (19, -1)])])
]
def labels (b : Nat × Nat) : List Nat :=
  ((List.range 5).filter fun i => b.1.testBit i) ++
  (((List.range 7).filter fun j => b.2.testBit j).map (· + 5))
def firstThreeRows (vs : List View) : List (Nat → Int) :=
  (vs.zip ([(1,0),(0,1),(1,1)] : List (Int × Int))).flatMap fun (v,n) =>
    v.flatMap fun b =>
      match labels b with
      | [] => []
      | u :: us => us.map fun w => fun j =>
        let k := (j % 11) + 1
        let s := if j < 11 then n.1 else n.2
        if k == u then s else if k == w then -s else 0
def rowCheck (c : Case) : Bool :=
  let (views,(u,v),ps) := c
  let rows := firstThreeRows views
  ((List.range 2).zip ps).all fun (axis,scale,terms) =>
    (List.range 22).all fun j =>
      let k := (j % 11) + 1
      let expected : Int :=
        if j / 11 != axis then 0
        else if k == u then scale else if k == v then -(scale : Int) else 0
      let actual := (terms.map fun (i,d) => d * (rows[i]?.getD (fun _ => 0)) j).sum
      actual == expected
set_option maxHeartbeats 5000000 in
theorem first_three_collision_row_identities : certs.all rowCheck = true := by decide
end ProofBridge1300

#print axioms ProofBridge1300.first_three_collision_row_identities
