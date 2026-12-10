import Lean
namespace ProofBridge.SevenSevenWitness
abbrev Pt := Int × Int
abbrev Atom := Pt × Int

def f : List Atom := [((0,0),2),((-1,21),1),((-5,21),1),((1,20),1),((-4,25),1),((5,-4),1),((4,1),1)]
def g : List Atom := [((0,21),2),((-1,1),1),((-5,25),1),((1,0),1),((-4,20),1),((5,0),1),((4,-4),1)]
def dirs : List Pt := [(1,0),(0,1),(1,1),(5,1)]
def project (d p : Pt) : Int := d.1*p.1+d.2*p.2
def fibers (d : Pt) (xs : List Atom) : List Int :=
  (xs.map fun e => project d e.1).eraseDups
def massOn (d : Pt) (q : Int) (xs : List Atom) : Int :=
  (xs.foldl (fun s e => if project d e.1 = q then s+e.2 else s) 0)
def compareMass (d : Pt) : Bool :=
  (fibers d (f++g)).all (fun q => massOn d q f == massOn d q g)

theorem each_projection : dirs.all compareMass = true := by decide
theorem all_distinct_centers : ((f++g).map Prod.fst).eraseDups.length = 14 := by decide
theorem positive_weights : (f++g).all (fun t => decide (0 < t.2)) = true := by decide
theorem line_counts : dirs.map (fun d => (fibers d (f++g)).length) = [7,6,6,6] := by decide

def blend4 (u v : Pt) : Pt := (4*u.1+v.1,4*u.2+v.2)
def scale5 (u : Pt) : Pt := (5*u.1,5*u.2)
theorem opposite_hull_edge_combinations :
    blend4 (1,20) (-4,25) = scale5 (0,21) ∧
    blend4 (-1,1) (4,-4) = scale5 (0,0) := by decide

#print axioms each_projection
#print axioms all_distinct_centers
#print axioms positive_weights
#print axioms line_counts
#print axioms opposite_hull_edge_combinations
end ProofBridge.SevenSevenWitness
