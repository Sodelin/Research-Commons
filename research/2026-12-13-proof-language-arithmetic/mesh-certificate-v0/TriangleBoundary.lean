import Init
import Init.Omega
set_option autoImplicit false

namespace TriangleBoundary
variable {P : Type}
structure Face (P : Type) where
  a : P
  b : P
  c : P

def circuit (e : P → P → Int) (f : Face P) : Int := e f.a f.b+e f.b f.c+e f.c f.a

theorem four_split (e : P → P → Int) (rev : ∀ x y, e y x = -e x y)
    (a b c p q r : P) :
    circuit e ⟨a,p,r⟩+circuit e ⟨p,b,q⟩+
      circuit e ⟨r,q,c⟩+circuit e ⟨p,q,r⟩ =
    (e a p+e p b)+(e b q+e q c)+(e c r+e r a) := by
  unfold circuit
  simp only
  rw [rev p r, rev q p, rev r q]
  omega

-- No spatial metric or midpoint arithmetic is needed for cancellation.
-- A supplied split operation only needs the additive oriented edge law.
theorem conserved (e : P → P → Int) (rev : ∀ x y, e y x = -e x y)
    (side : P → P → P) (additive : ∀ x y, e x (side x y)+e (side x y) y=e x y)
    (f : Face P) :
    let p := side f.a f.b
    let q := side f.b f.c
    let r := side f.c f.a
    circuit e ⟨f.a,p,r⟩+circuit e ⟨p,f.b,q⟩+
      circuit e ⟨r,q,f.c⟩+circuit e ⟨p,q,r⟩ = circuit e f := by
  dsimp only
  rw [four_split e rev,additive,additive,additive]
  rfl

-- Adaptive triangle tree; each subtree may terminate independently.
inductive Mesh (P : Type) where
  | leaf : Face P → Mesh P
  | split : Mesh P → Mesh P → Mesh P → Mesh P → Mesh P

def value (e : P → P → Int) : Mesh P → Int
  | .leaf f => circuit e f
  | .split t u v w => value e t+value e u+value e v+value e w

inductive Fits (side : P → P → P) : Face P → Mesh P → Prop where
  | leaf (f : Face P) : Fits side f (.leaf f)
  | split (a b c : P) (t u v w : Mesh P)
      (ht : Fits side ⟨a,side a b,side c a⟩ t)
      (hu : Fits side ⟨side a b,b,side b c⟩ u)
      (hv : Fits side ⟨side c a,side b c,c⟩ v)
      (hw : Fits side ⟨side a b,side b c,side c a⟩ w) :
      Fits side ⟨a,b,c⟩ (.split t u v w)

theorem adaptive_conservation (e : P → P → Int) (rev : ∀ x y, e y x = -e x y)
    (side : P → P → P) (additive : ∀ x y, e x (side x y)+e (side x y) y=e x y)
    {f : Face P} {m : Mesh P} (fit : Fits side f m) :
    value e m = circuit e f := by
  induction fit with
  | leaf f => rfl
  | split a b c t u v w _ _ _ _ it iu iv iw =>
    simp only [value,it,iu,iv,iw]
    exact conserved e rev side additive ⟨a,b,c⟩

-- A finite exact counterpart to the antiderivative question.
-- The edge must be supplied on every pair in the domain, not just on
-- edges of a graph whose missing triangles might conceal a pole.
theorem potential_iff (e : P → P → Int) (rev : ∀ x y, e y x = -e x y)
    (anchor : P) :
    (∃ value : P → Int, ∀ x y, e x y=value y-value x) ↔
      ∀ f : Face P, circuit e f=0 := by
  constructor
  · rintro ⟨pay,h⟩ f
    unfold circuit
    rw [h,h,h]
    omega
  · intro h
    refine ⟨e anchor, ?_⟩
    intro x y
    have closed := h ⟨anchor,x,y⟩
    change e anchor x+e x y+e y anchor=0 at closed
    rw [rev anchor y] at closed
    omega

abbrev G := Int × Int
def gadd (a b : G) : G := (a.1+b.1,a.2+b.2)
def gsub (a b : G) : G := (a.1-b.1,a.2-b.2)
def gmul (a b : G) : G := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def conj (a : G) : G := (a.1,-a.2)
def det (a b : G) : Int := a.1*b.2-a.2*b.1

-- Midpoint quadrature multiplied by two, so no division is required.
theorem linear_edge (a b : G) :
    gmul (gadd a b) (gsub b a) = gsub (gmul b b) (gmul a a) := by
  apply Prod.ext <;> simp only [gadd,gsub,gmul,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] <;> omega

theorem linear_closed (a b c : G) :
    gadd (gadd (gmul (gadd a b) (gsub b a)) (gmul (gadd b c) (gsub c b)))
      (gmul (gadd c a) (gsub a c)) = (0,0) := by
  rw [linear_edge,linear_edge,linear_edge]
  apply Prod.ext <;> simp only [gadd,gsub] <;> omega

-- Conjugation is real-linear but not complex-linear. The surviving term
-- in the imaginary coordinate is the oriented determinant.
theorem conjugate_edge (a b : G) :
    (gmul (conj (gadd a b)) (gsub b a)).2 = 2*det a b := by
  have two : (2:Int)*det a b = det a b + det a b := by omega
  rw [two]
  simp only [gadd,gsub,gmul,conj,det,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
    Int.neg_mul,Int.mul_neg,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

theorem conjugate_closed (a b c : G) :
    (gadd (gadd (gmul (conj (gadd a b)) (gsub b a))
                (gmul (conj (gadd b c)) (gsub c b)))
          (gmul (conj (gadd c a)) (gsub a c))).2 =
      2*(det a b+det b c+det c a) := by
  change (gmul (conj (gadd a b)) (gsub b a)).2+
          (gmul (conj (gadd b c)) (gsub c b)).2+
          (gmul (conj (gadd c a)) (gsub a c)).2 = _
  rw [conjugate_edge,conjugate_edge,conjugate_edge]
  omega

#print axioms potential_iff
#print axioms four_split
#print axioms adaptive_conservation
#print axioms linear_closed
#print axioms conjugate_closed
end TriangleBoundary

/-!
## Six-lane contour checkpoint

Kernel boundary: all the displayed theorems above are checked in stock Lean.
For geometric midpoint quadrature, its integer complex-pair arithmetic uses
twice the actual value. The conjugate-linear triangle contribution before
that clearing is twice imaginary unit times oriented area; the ordinary
complex-linear contribution vanishes. These are exact finite identities,
not contour integrability or a general Cauchy integral theorem.

1. Boundary lane (hand): Interior edges cancel with the same sampling in
   reverse. At uniform depth k the surviving edge ledger is the subdivided
   outer boundary. For a nonconforming mesh resolve T-junctions by using a
   shared segmentation and sampling, or prove additivity of the edge value.
   For an adaptive tree with additive side values, the arbitrary-depth law
   above is native. A midpoint sum on one coarse edge is NOT in general
   equal to the midpoint sums on its two halves.

2. Local guard lane (hand): it is enough to have a quadratic Taylor
   remainder bound at an anchor for the boundary sample points. Multiply
   its coefficient by perimeter and squared diameter for a local error
   budget; boundary second moments improve the sharp geometric factor to
   one half for closed triangles and anchors in them. Uniform midpoint
   refinement makes the sum of the simple budgets halve at each level.

3. Cauchy names lane (hand): exact rational tagged contour sums under a
   uniform modulus have a common-refinement bound. On a path of finite
   certified variation the bound is that variation times the integrand
   modulus at the sum of mesh sizes; no path derivative is required.
   Reversal and rational splits are exact before taking the limit. For
   reciprocal, minimizing squared distance to a rational segment is an
   exact rational quadratic, so an explicitly off-segment pole supplies
   the needed modulus. This is not yet a native contour construction.

4. Rational-function lane (hand): cancel the center factor in the
   cross-multiplied polynomial numerator exactly. For a denominator
   guarded over the filled triangle the remaining rational part has zero
   boundary integral by uniform refinement. The pole period reduces to a
   centered square by oriented annular dissection; four equal contributions
   leave eight times the imaginary unit times the real integral of reciprocal
   one-plus-square on the unit interval. Extra interior poles break the
   simple formula: a boundary-only nonvanishing check is not enough.
   Repeating exact division yields the proposed extension to all Taylor
   coefficients, not a kernel-checked result here.

5. Strong global lane (hand): if only pointwise first-order remainders
   are given, a nonzero signed contour would select one shrinking path of
   high error per geometric weight. Use approximate child selection with
   summable losses, plus an explicit limit-point name. Local cancellation
   at that one point contradicts the retained error. This route does not
   require derivative continuity or a uniform derivative radius, but it
   does require actual oriented edge integrals and the shrinking-path bridge.

6. Root, Lean: the finite arbitrary-input cancellation law and affine
   algebra were checked without an integral, metric, clock, or analytic
   import. A single split is direct; arbitrary supplied trees use structural
   induction. The separate potential equivalence applies when all pair
   edges on the domain are supplied. Do not use it on a punctured domain
   by pretending all those edges exist and are admissible.

Next useful native obligation: state the bound for the ACTUAL midpoint
reciprocal edge ledger at an arbitrary common depth with its integer guard,
then transport it into a single Cauchy name. No completed integral is needed
to state the finite bound; do not assume equality to the coarse approximation.
-/
