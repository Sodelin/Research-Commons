import JetMass
import GaugeRecode
set_option autoImplicit false
namespace ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval Away)
open PoleFixture (In)
open AdjacentSplice (Same)
variable {a b : Value} {f : Form} {d x y k i j : Int}

def gain (a b : Value) (f : Form) : Int :=
  let M := mass a b f
  4 * (M*M*M)

def residue (p q : Poly) (x y : Int) :=
  correction p q x y * val q x - numerator p q x x * edge q x y

theorem regroup {M N : Int} {p q : Poly} (u : Jet d x y M p) (v : Jet d x y M q)
    (w : Jet d x y N q) :
    absI (d*d*residue p q x y) ≤ 4*(M*M*N) := by
  have n : absI (d * numerator p q x x) ≤ M*M+M*M := by
    unfold numerator
    rw [Int.mul_sub,←Int.mul_assoc,Int.mul_left_comm d (val p x)]
    exact minus (prod u.atD v.atX) (prod u.atX v.atD)
  have c : absI (d*d * correction p q x y) ≤ M*M+M*M := by
    unfold correction
    rw [Int.mul_sub,←Int.mul_assoc,Int.mul_left_comm (d*d) (val p x)]
    exact minus (prod u.atB v.atX) (prod u.atX v.atB)
  have eq : d*d*residue p q x y =
      d*d*correction p q x y * val q x - (d*numerator p q x x)*(d*edge q x y) := by
    unfold residue
    rw [Int.mul_sub,←Int.mul_assoc]
    congr 1
    ac_rfl
  rw [eq]
  have r := minus (prod c w.atX) (prod n w.atE)
  rw [Int.add_mul] at r
  exact Int.le_trans r (by omega)

theorem uniform_bound (h : Safe a b f) (p : 0<d)
    (hx : In a b ⟨x,d,p⟩) (hy : In a b ⟨y,d,p⟩) :
    let r := compile d f
    let u := val r.2 x
    let v := val r.2 y
    absI (d*d*residue r.1 r.2 x y) ≤ gain a b f * absI (u*u*v) := by
  obtain ⟨s,t⟩ := jets h p hx hy hx
  have w := (jets h p hx hy hy).2
  apply Int.le_trans (regroup s t w)
  dsimp only [gain]
  rw [norm_mul,norm_mul]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  exact Int.le_refl _

def strict (d x y k : Int) (z : Poly × Poly) :=
  let u := val z.2 x
  let v := val z.2 y
  let a := val z.1 y*u - val z.1 x*v
  let b := numerator z.1 z.2 x x
  k * absI (d * (a*u - (y-x)*b*v)) < absI ((y-x)*(u*u*v))

theorem strict_rate (h : Safe a b f) (p : 0<d)
    (hx : In a b ⟨x,d,p⟩) (hy : In a b ⟨y,d,p⟩)
    (hk : 0<k) (nz : y≠x) (small : k*gain a b f*absI (y-x) < d) :
    strict d x y k (compile d f) := by
  let z := compile d f
  let B := val z.2 x * val z.2 x * val z.2 y
  let E := residue z.1 z.2 x y
  have ux : val z.2 x ≠ 0 := (compiler_exact h _ hx).2
  have uy : val z.2 y ≠ 0 := (compiler_exact h _ hy).2
  have pb : 0<absI B := norm_pos (Int.mul_ne_zero (Int.mul_ne_zero ux ux) uy)
  have pw : 0<absI (y-x) := norm_pos (by omega)
  have wr := Int.mul_pos pw pb
  have t := Int.mul_lt_mul_of_pos_right small wr
  have q := Int.mul_le_mul_of_nonneg_left (uniform_bound h p hx hy)
    (Int.le_of_lt (Int.mul_pos hk (Int.mul_pos pw pw)))
  have ed : absI d = d := Int.natAbs_of_nonneg (Int.le_of_lt p)
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt p)
  dsimp only [strict]
  rw [program_exact_remainder]
  change d*(k*absI (d*((y-x)*(y-x)*E))) < d * absI ((y-x)*B)
  calc
    _ = (k*(absI (y-x)*absI (y-x))) * absI (d*d*E) := by
      simp only [norm_mul,ed]
      ac_rfl
    _ ≤ _ := q
    _ = (k*gain a b f*absI (y-x)) * (absI (y-x)*absI B) := by dsimp only [B,z];ac_rfl
    _ < d * (absI (y-x)*absI B) := t
    _ = _ := by rw [norm_mul (y-x) B]

#print axioms regroup
#print axioms uniform_bound
#print axioms strict_rate

theorem gain_pos (h : Safe a b f) : 0<gain a b f :=
  Int.mul_pos (by decide) (Int.mul_pos (Int.mul_pos (mass_pos h) (mass_pos h)) (mass_pos h))

-- Independent positive denominator codes, including unreduced signs and reversed orientation.
theorem arbitrary {tree : RationalProgram.Tree} (cert : RationalProgram.verify a b tree f=true) {u v : Value}
    (hx : In a b u) (hy : In a b v) (hk : 0<k) (nz : ¬Same u v)
    (near : MovingWindow.Near (k*gain a b f) u v) :
    strict (u.d*v.d) (u.v*v.d) (v.v*u.d) k (compile (u.d*v.d) f) := by
  have h := RationalProgram.sound cert
  have p := Int.mul_pos u.pos v.pos
  have ex : Same u ⟨u.v*v.d,u.d*v.d,p⟩ := by
    dsimp only [Same];ac_rfl
  have ey : Same v ⟨v.v*u.d,u.d*v.d,p⟩ := by
    dsimp only [Same];ac_rfl
  have xx : In a b ⟨u.v*v.d,u.d*v.d,p⟩ :=
    ⟨GaugeReplay.carryLe rfl ex hx.1,GaugeReplay.carryLe ex rfl hx.2⟩
  have yy : In a b ⟨v.v*u.d,u.d*v.d,p⟩ :=
    ⟨GaugeReplay.carryLe rfl ey hy.1,GaugeReplay.carryLe ey rfl hy.2⟩
  apply strict_rate h p xx yy hk (fun w => nz w.symm)
  obtain ⟨l,r⟩ := near
  unfold RelationalTail.Sep at l r
  rw [Int.mul_comm v.d u.d] at r
  have e : absI (v.v*u.d-u.v*v.d) = v.v*u.d-u.v*v.d ∨
      absI (v.v*u.d-u.v*v.d) = u.v*v.d-v.v*u.d := by unfold absI;omega
  rcases e with e|e
  · rw [e];exact Int.lt_of_not_ge l
  rw [e];exact Int.lt_of_not_ge r

#print axioms gain_pos
#print axioms arbitrary
end ReverseResidual1943
