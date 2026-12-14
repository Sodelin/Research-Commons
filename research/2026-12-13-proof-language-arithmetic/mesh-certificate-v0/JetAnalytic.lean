import JetScale
set_option autoImplicit false
namespace ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval Away)
open PoleFixture (In)
open AdjacentSplice (Same)
variable {a b : Value} {f : Form} {d x y k i j : Int}

def sharp (k : Int) (r s : Raw) :=
  k * absI (r.1*s.2 - s.1*r.2) < absI (r.2*s.2)

def sec (d x y : Int) (L R : Raw) : Raw :=
  (d*(R.1*L.2 - L.1*R.2),(y-x)*L.2*R.2)

def slope (f : Form) (u v : Value) : Raw :=
  sec (u.d*v.d) (u.v*v.d) (v.v*u.d) (projective f u) (projective f v)

theorem remove {L R L' R' : Raw} {A B : Int} (h : sharp k L' R')
    (hl : L'.1=A*L.1) (dl : L'.2=A*L.2) (hr : R'.1=B*R.1) (dr : R'.2=B*R.2) :
    sharp k L R := by
  unfold sharp at *
  have w : L'.1*R'.2 - R'.1*L'.2 = (A*B)*(L.1*R.2-R.1*L.2) := by
    rw [hl,dl,hr,dr,Int.mul_sub]
    congr 1 <;> ac_rfl
  have s : L'.2*R'.2=(A*B)*(L.2*R.2) := by rw [dl,dr]; ac_rfl
  rw [w,s,norm_mul,norm_mul (A*B) (L.2*R.2),Int.mul_left_comm k] at h
  exact Int.lt_of_mul_lt_mul_left h (nonneg _)

theorem expand {f : Form} (h : strict d x y k (compile d f))
    (nz : val (compile d f).2 x≠0) :
    let r := compile d f
    sharp k (sec d x y (val r.1 x,val r.2 x) (val r.1 y,val r.2 y)) (formal f d x) := by
  let r := compile d f
  let A := val r.1 y * val r.2 x - val r.1 x * val r.2 y
  let U := val r.2 x
  let V := val r.2 y
  let N := numerator r.1 r.2 x x
  let w := y-x
  change k*absI (d*A*(U*U) - d*N*(w*U*V)) < absI (w*U*V*(U*U))
  have l : d*A*(U*U) - d*N*(w*U*V) = U*(d*(A*U-w*N*V)) := by
    simp only [Int.mul_sub]
    congr 1 <;> ac_rfl
  have s : w*U*V*(U*U)=U*(w*(U*U*V)) := by ac_rfl
  rw [l,s,norm_mul U,norm_mul U,Int.mul_left_comm k]
  exact Int.mul_lt_mul_of_pos_left h (norm_pos nz)

theorem slope_nonzero (h : Safe a b f) {u v : Value} (hu : In a b u)
    (hv : In a b v) (nz : ¬Same u v) : (slope f u v).2 ≠ 0 := by
  have ne : v.v*u.d-u.v*v.d ≠ 0 := by unfold Same at nz; omega
  exact Int.mul_ne_zero (Int.mul_ne_zero ne (compiler_exact h u hu).2) (compiler_exact h v hv).2

theorem analytic {tree : RationalProgram.Tree} (cert : RationalProgram.verify a b tree f=true) {u v : Value}
    (hx : In a b u) (hy : In a b v) (hk : 0<k) (nz : ¬Same u v)
    (near : MovingWindow.Near (k*gain a b f) u v) :
    (slope f u v).2 ≠ 0 ∧ 0 < (formal f u.d u.v).2 ∧
    sharp k (slope f u v) (formal f u.d u.v) := by
  have h := RationalProgram.sound cert
  refine ⟨slope_nonzero h hx hy nz,formal_nonzero h hx,?_⟩
  obtain ⟨A,pa,ag,af⟩ := homogeneous f u.d u.v v.pos
  obtain ⟨B,pb,bg,bf⟩ := homogeneous f v.d v.v u.pos
  obtain ⟨C,_,cl,cr⟩ := scales_formal f u.d u.v v.pos
  have z := af.v
  have zz := bf.v
  have y := bg.v
  rw [Int.mul_comm v.d u.d] at zz y
  have n : val (compile (u.d*v.d) f).2 (u.v*v.d) ≠ 0 := by
    rw [z]
    exact Int.mul_ne_zero (Int.ne_of_gt pa) (compiler_exact h _ hx).2
  have w := expand (arbitrary cert hx hy hk nz near) n
  apply remove (A:=A*B) w _ _ cl cr
  · dsimp only [slope,sec,projective]
    rw [ag.v,z,y,zz]
    simp only [Int.mul_sub]
    congr 1 <;> ac_rfl
  dsimp only [slope,sec,projective]
  rw [z,zz];ac_rfl

#print axioms remove
#print axioms expand
#print axioms slope_nonzero
#print axioms analytic
end ReverseResidual1943
