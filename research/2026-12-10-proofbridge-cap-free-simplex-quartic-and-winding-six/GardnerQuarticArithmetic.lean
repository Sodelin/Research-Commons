import Std
namespace ProofBridge
def insideCentres : List (Int × Int) :=
  [(-4,2),(-3,-1),(-2,-4),(-1,3),(1,-3),(2,4),(3,1),(4,-2)]
def outsideCentres : List (Int × Int) :=
  [(-4,1),(-3,-2),(-2,3),(-1,-4),(1,4),(2,-3),(3,2),(4,-1)]
def profileHistogram (u v : Int) (c : List (Int × Int)) : List Nat :=
  (List.range 17).map (fun (k : Nat) => (c.map (fun (x,y) => u*x+v*y)).count (Int.ofNat k - 8))

theorem profile_support :
  ([ (1,0), (0,1), (2,1), (-1,2) ] : List (Int × Int)).all
    (fun (u,v) => (insideCentres ++ outsideCentres).all
      (fun (x,y) => decide (-8 ≤ u*x+v*y ∧ u*x+v*y ≤ 8))) = true := by decide
theorem four_profile_lists :
  profileHistogram 1 0 insideCentres = profileHistogram 1 0 outsideCentres ∧
  profileHistogram 0 1 insideCentres = profileHistogram 0 1 outsideCentres ∧
  profileHistogram 2 1 insideCentres = profileHistogram 2 1 outsideCentres ∧
  profileHistogram (-1) 2 insideCentres = profileHistogram (-1) 2 outsideCentres := by decide
def quarticValue (f : Int → Int → Int) : Int :=
  (insideCentres.map (fun (x,y) => f x y)).sum -
  (outsideCentres.map (fun (x,y) => f x y)).sum
/-- Coefficients in u^4,u^3v,u^2v^2,uv^3,v^4 order for sum differences
of (ux+vy)^4. They are exactly those of 168*uv*(2*u+v)*(-u+2*v). -/
theorem fourth_moment_coefficients :
  [quarticValue (fun x _ => x^4),
   4 * quarticValue (fun x y => x^3*y),
   6 * quarticValue (fun x y => x^2*y^2),
   4 * quarticValue (fun x y => x*y^3),
   quarticValue (fun _ y => y^4)] = [0,-336,504,336,0] := by decide
theorem quartic_certificate_coefficient :
  quarticValue (fun x y => (3*x+y)^2*(x-3*y)^2) = 71*168 := by decide
theorem integer_disk_margin :
  (21:Nat)^2 * 2500 > 1001^2 + 100000 ∧ (1100:Nat) > 1050 + 1 := by decide
end ProofBridge
