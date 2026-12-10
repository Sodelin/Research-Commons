import Std
namespace ProofBridge1315

/- Independently recompute an integer-scaled moment matrix for one strict
heptagon and replay modular pivot elimination. Analytic geometry, genericity,
and the usual implication from modular pivots to rational rank are separate. -/
abbrev P := Int × Int
def vertices : List P := (List.range 7).map fun (i : Nat) =>
  let x : Int := Int.ofNat i
  (x, x^3+x^2)
def normals : List P := [(0,1),(-1,0),(-1,2),(-2,-1)]
def inner (u v : P) : Int := u.1*v.1 + u.2*v.2
def diff (a b : P) : P := (a.1-b.1,a.2-b.2)
def det (a b : P) : Int := a.1*b.2-a.2*b.1
def vertex (i : Nat) : P := vertices[i]?.getD (0,0)
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | i+1, j+1 => binom i j + binom i (j+1)
def entry60 (n : P) (d col : Nat) : Int :=
  ((List.range 7).map fun i =>
    let j := (i+1)%7
    let p := vertex i
    let q := vertex j
    let e := diff q p
    let da := inner n p
    let db := inner n e
    let v := if col%2==0 then e.2 else -e.1
    let u := col/2
    ((List.range (d+1)).map fun l =>
      let c : Int := binom d l
      let w0 : Int := if u==i then 60/((l+1)*(l+2)) else 0
      let w1 : Int := if u==j then 60/(l+2) else 0
      c * da^(d-l) * db^l * v * (w0+w1)).sum).sum
def momentMatrix : List (List Int) :=
  (List.range 5).flatMap fun d =>
    (normals.take (d+1)).map fun n => (List.range 14).map (entry60 n d)
def residue (x : Int) : Int := x % 11
def leading (r : List Int) : Int := r.head?
  |>.getD 0
def pivotRun : Nat → List (List Int) → Bool
  | 0, rows => rows.isEmpty
  | k+1, rows =>
    match rows.findIdx? (fun r => residue (leading r) != 0) with
    | none => false
    | some i =>
      let p := rows[i]?.getD []
      let others := rows.eraseIdx i
      let v := leading p
      let step := fun r : List Int =>
        let w := leading r
        (r.tail.zip p.tail).map fun (a,b) => residue (v*a-w*b)
      pivotRun k (others.map step)
def triplesPositive : Bool :=
  (List.range 7).all fun i => (List.range 7).all fun j => (List.range 7).all fun k =>
    if i < j ∧ j < k then decide (0 < det (diff (vertex j) (vertex i))
      (diff (vertex k) (vertex i))) else true
theorem heptagon_fixture_strict : triplesPositive = true := by decide
theorem eleven_trial : ((List.range 11).drop 2).all (fun k => 11%k != 0) = true := by decide
theorem heptagon_modular_full_pivots : pivotRun 14 momentMatrix = true := by decide
end ProofBridge1315
#print axioms ProofBridge1315.heptagon_fixture_strict
#print axioms ProofBridge1315.eleven_trial
#print axioms ProofBridge1315.heptagon_modular_full_pivots

