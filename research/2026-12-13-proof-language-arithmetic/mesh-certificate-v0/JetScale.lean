import JetRate
set_option autoImplicit false
namespace ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval Away)
open PoleFixture (In)
open AdjacentSplice (Same)
variable {a b : Value} {f : Form} {d x y k i j : Int}

structure Scales (s A x : Int) (p p' : Poly) : Prop where
  v : val p' (x*s) = A * val p x
  e : s * edge p' (x*s) (x*s) = A * edge p x x

variable {s A B : Int} {p p' q q' : Poly}
theorem Scales.sum (u : Scales s A x p p') (v : Scales s A x q q') :
    Scales s A x (.sum p q) (.sum p' q') := by
  constructor
  · rw [val,val,u.v,v.v,Int.mul_add]
  rw [edge,edge,Int.mul_add,u.e,v.e,Int.mul_add]

theorem Scales.prod (u : Scales s A x p p') (v : Scales s B x q q') :
    Scales s (A*B) x (.prod p q) (.prod p' q') := by
  constructor
  · rw [val,val,u.v,v.v];ac_rfl
  rw [edge,edge,Int.mul_add,←Int.mul_assoc,u.e,Int.mul_left_comm s (val p' _),v.e,u.v,v.v,Int.mul_add]
  congr 1 <;> ac_rfl

theorem homogeneous (f : Form) (d x : Int) (hs : 0<s) :
    ∃ A, 0<A ∧ Scales s A x (compile d f).1 (compile (d*s) f).1 ∧
                 Scales s A x (compile d f).2 (compile (d*s) f).2 := by
  induction f with
  | input =>
    refine ⟨s,hs,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> simp only [compile,val,edge,Int.mul_comm]
  | const c =>
    refine ⟨1,by decide,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> simp only [compile,val,edge,Int.one_mul,Int.mul_zero]
  | prod f g L R =>
    obtain ⟨l,h,a,b⟩ := L
    obtain ⟨r,j,u,v⟩ := R
    exact ⟨l*r,Int.mul_pos h j,a.prod u,b.prod v⟩
  | sum f g L R =>
    obtain ⟨l,h,a,b⟩ := L
    obtain ⟨r,j,u,v⟩ := R
    have t := u.prod b
    rw [Int.mul_comm r l] at t
    exact ⟨l*r,Int.mul_pos h j,(a.prod v).sum t,b.prod v⟩
  | recip n f L =>
    obtain ⟨l,h,a,b⟩ := L
    exact ⟨l,h,b,a⟩

def formal (f : Form) (d x : Int) : Raw :=
  let r := compile d f
  (d * numerator r.1 r.2 x x, val r.2 x * val r.2 x)

theorem scales_formal (f : Form) (d x : Int) (hs : 0<s) :
    ∃ t, 0<t ∧ (formal f (d*s) (x*s)).1 = t * (formal f d x).1 ∧
                (formal f (d*s) (x*s)).2 = t * (formal f d x).2 := by
  obtain ⟨A,ha,u,v⟩ := homogeneous f d x hs
  refine ⟨A*A,Int.mul_pos ha ha,?_,?_⟩
  · dsimp only [formal,numerator]
    rw [Int.mul_assoc d s,Int.mul_sub s,←Int.mul_assoc s,Int.mul_left_comm s (val _ _),
      u.e,v.e,u.v,v.v]
    simp only [Int.mul_sub]
    congr 1 <;> ac_rfl
  dsimp only [formal]
  rw [v.v];ac_rfl

theorem formal_nonzero (h : Safe a b f) {u : Value} (hu : In a b u) :
    0 < (formal f u.d u.v).2 := by
  have z := (compiler_exact h u hu).2
  let t := val (compile u.d f).2 u.v
  have nz : t ≠ 0 := z
  by_cases w : 0 < t
  · exact Int.mul_pos w w
  exact Int.mul_pos_of_neg_of_neg (show t < 0 by omega) (show t < 0 by omega)

theorem formal_same (f : Form) {u v : Value}
    (e : Same u v) : rawSame (formal f u.d u.v) (formal f v.d v.v) := by
  obtain ⟨A,p,l,r⟩ := scales_formal f u.d u.v v.pos
  obtain ⟨B,q,x,y⟩ := scales_formal f v.d v.v u.pos
  rw [Int.mul_comm v.d u.d,←e,l] at x
  rw [Int.mul_comm v.d u.d,←e,r] at y
  unfold rawSame
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
  rw [←Int.mul_assoc,x,Int.mul_left_comm A, y]
  ac_rfl

#print axioms homogeneous
#print axioms scales_formal
#print axioms formal_nonzero
#print axioms formal_same
end ReverseResidual1943
