import Std
namespace ProofBridge1345

/- Exact endpoint orientation and integer determinant arithmetic.
The 6:7 geometric/count reduction is a separate hand proof. -/
def endpoints (a b c d : Bool) : List Nat :=
  [if a then 1 else 0, if b then 2 else 1,
   if c then 3 else 2, if d then 0 else 3]

theorem unique_endpoint_orientation (a b c d : Bool) :
    (endpoints a b c d).eraseDups.length = 4 ↔
      a=b ∧ b=c ∧ c=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

abbrev Point := Int × Int
def det (a b : Point) : Int := a.1*b.2-a.2*b.1
def minus (a b : Point) : Point := (a.1-b.1,a.2-b.2)
def plus (a b : Point) : Point := (a.1+b.1,a.2+b.2)
def zero : Point := (0,0)

theorem det_t_sub (t a b : Point) :
    det (minus t a) b = det t b - det a b := by
  simp only [det, minus, Int.sub_mul]
  omega

theorem det_same (a : Point) : det a a = 0 := by
  simp [det, Int.mul_comm]

theorem det_rel_x (t a b : Point) :
    t.1*det a b = a.1*det t b-b.1*det t a := by
  simp only [det, Int.mul_sub]
  have h₀ : t.1*(a.1*b.2) = a.1*(t.1*b.2) := by ac_rfl
  have h₁ : t.1*(a.2*b.1) = b.1*(t.1*a.2) := by ac_rfl
  have h₂ : a.1*(t.2*b.1) = b.1*(t.2*a.1) := by ac_rfl
  omega

theorem det_rel_y (t a b : Point) :
    t.2*det a b = a.2*det t b-b.2*det t a := by
  simp only [det, Int.mul_sub]
  have h₀ : t.2*(a.1*b.2) = b.2*(t.2*a.1) := by ac_rfl
  have h₁ : t.2*(a.2*b.1) = a.2*(t.2*b.1) := by ac_rfl
  have h₂ : a.2*(t.1*b.2) = b.2*(t.1*a.2) := by ac_rfl
  omega

theorem opposing_lines_intersection (D a b : Point)
    (hab : det a b ≠ 0) (ha : det (minus D b) a = 0)
    (hb : det (minus D a) b = 0) :
    D = plus a b := by
  rw [det_t_sub] at ha hb
  have hanti : det b a = -det a b := by
    simp only [det, Int.mul_comm b.1 a.2, Int.mul_comm b.2 a.1]
    omega
  rw [hanti] at ha
  have hx := det_rel_x D a b
  have hy := det_rel_y D a b
  have h₁ : det D a = -det a b := by omega
  have h₂ : det D b = det a b := by omega
  rw [h₁, h₂, Int.mul_neg] at hx hy
  have hxx : (D.1-a.1-b.1)*det a b=0 := by
    simp only [Int.sub_mul]; omega
  have hyy : (D.2-a.2-b.2)*det a b=0 := by
    simp only [Int.sub_mul]; omega
  have h₃ := (Int.mul_eq_zero.mp hxx).resolve_right hab
  have h₄ := (Int.mul_eq_zero.mp hyy).resolve_right hab
  apply Prod.ext
  · change D.1 = a.1+b.1; omega
  · change D.2 = a.2+b.2; omega

theorem cycle_opposite_edges_force_coincidence (D a b c d : Point)
    (ha : D = plus a c) (hb : D = plus b d)
    (hcycle : plus (plus a b) (plus c d) = zero) :
    D = zero := by
  have hx := congrArg Prod.fst hcycle
  have hy := congrArg Prod.snd hcycle
  have ha₁ := congrArg Prod.fst ha
  have ha₂ := congrArg Prod.snd ha
  have hb₁ := congrArg Prod.fst hb
  have hb₂ := congrArg Prod.snd hb
  simp only [plus, zero] at hx hy ha₁ ha₂ hb₁ hb₂
  apply Prod.ext
  · change D.1=0; omega
  · change D.2=0; omega

def allowed : List Point := [(0,0),(1,1),(-1,0),(0,-1)]
def allowed_cofactors : Bool :=
  allowed.all fun a => allowed.all fun b =>
    decide (-1 ≤ det a b ∧ det a b ≤ 1)

theorem cd_cofactor_cap : allowed_cofactors = true := by decide

def entry (mask row col : Nat) : Int :=
  if mask.testBit (3*row+col) then 1 else -1
def signDet (m : Nat) : Int :=
  entry m 0 0*(entry m 1 1*entry m 2 2-entry m 1 2*entry m 2 1) -
  entry m 0 1*(entry m 1 0*entry m 2 2-entry m 1 2*entry m 2 0) +
  entry m 0 2*(entry m 1 0*entry m 2 1-entry m 1 1*entry m 2 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sign_corner_cap :
    (List.range 512).all (fun m => decide (-4 ≤ signDet m ∧ signDet m ≤ 4)) = true :=
  by decide


/-- Integer polynomial identities for the two possible unit-count discrepancies
in a nonconsolidated five-fiber view; the real quadratic argument is hand. -/
theorem double_deficit_residual (u v : Int) :
    u*u-2*(v*v)+(v+v-u)*(v+v-u) = 2*((u-v)*(u-v)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm v u]
  omega

theorem two_deficit_residual (u v w : Int) :
    u*u-v*v-w*w+(v+w-u)*(v+w-u) = 2*((u-v)*(u-w)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
    Int.mul_comm v u, Int.mul_comm w u, Int.mul_comm w v]
  omega

theorem collinear_three_not_equidistant (a b c : Int) (h : a<c) :
    ¬ (b-a=c-b ∧ c-a=b-a) := by omega

end ProofBridge1345
#print axioms ProofBridge1345.unique_endpoint_orientation
#print axioms ProofBridge1345.opposing_lines_intersection
#print axioms ProofBridge1345.cycle_opposite_edges_force_coincidence
#print axioms ProofBridge1345.cd_cofactor_cap
#print axioms ProofBridge1345.sign_corner_cap

#print axioms ProofBridge1345.double_deficit_residual
#print axioms ProofBridge1345.two_deficit_residual
#print axioms ProofBridge1345.collinear_three_not_equidistant

