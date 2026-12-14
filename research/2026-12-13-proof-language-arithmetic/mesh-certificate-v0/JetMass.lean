import JetEnvelope
set_option autoImplicit false
namespace ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval Away)
open PoleFixture (In)
open AdjacentSplice (Same)
variable {a b : Value} {f : Form} {d x y k i j : Int}

def mass (a b : Value) : Form → Int
  | .input => RationalProgram.bound a b .input
  | .const c => absI c.v + 1
  | .sum f g => 6*(mass a b f*mass a b g)
  | .prod f g => 3*(mass a b f*mass a b g)
  | .recip n f => n*mass a b f

theorem mass_pos (h : Safe a b f) : 0 < mass a b f := by
  induction f with
  | input => exact (RationalProgram.bounded (a:=a) (b:=b) (f:=.input) h).1
  | const c => rw [mass];have := nonneg c.v;omega
  | sum f g i j | prod f g i j =>
    exact Int.mul_pos (by decide) (Int.mul_pos (i h.1) (j h.2))
  | recip n f i => exact Int.mul_pos h.2.1 (i h.1)

theorem RatioLower {n B : Int} {z : Value} (p : 0<n) (h : Away n z)
    (q : readPair (compile d f) i z) (nn : 0<B) :
    B * absI (val (compile d f).2 i) ≤ n * B * absI (val (compile d f).1 i) := by
  have e : z.d ≤ n*absI z.v := by
    have l : z.v≤absI z.v := Int.le_natAbs
    have r : -z.v≤absI z.v := by
      have s := @Int.le_natAbs (-z.v)
      rw [Int.natAbs_neg] at s
      exact s
    exact h.elim (fun t => Int.le_trans t (Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt p)))
      (fun t => Int.le_trans t (Int.mul_le_mul_of_nonneg_left r (Int.le_of_lt p)))
  have eq := congrArg absI q.1
  have k : absI z.d=z.d := Int.natAbs_of_nonneg (Int.le_of_lt z.pos)
  rw [norm_mul,norm_mul,k] at eq
  apply Int.le_of_mul_le_mul_right _ z.pos
  calc
    _ = B * (z.d * absI (val (compile d f).2 i)) := by ac_rfl
    _ ≤ B * (n*absI z.v * absI (val (compile d f).2 i)) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right e (nonneg _)) (Int.le_of_lt nn)
    _ = _ := by rw [Int.mul_assoc n,←eq];ac_rfl

theorem jets (h : Safe a b f) (p : 0<d)
    (hx : In a b ⟨x,d,p⟩) (hy : In a b ⟨y,d,p⟩) (ht : In a b ⟨i,d,p⟩) :
    let z := compile d f
    Jet d x y (mass a b f * absI (val z.2 i)) z.1 ∧
    Jet d x y (mass a b f * absI (val z.2 i)) z.2 := by
  induction f with
  | input =>
    let M := mass a b .input
    have t : M*d ≥ d := by
      have k := Int.mul_le_mul_of_nonneg_right (show 1≤M from mass_pos (a:=a) (b:=b) (f:=.input) h)
        (Int.le_of_lt p)
      rw [Int.one_mul] at k
      exact k
    have norm {z : Int} (v : In a b ⟨z,d,p⟩) : absI z ≤ M*d := by
      obtain ⟨l,r⟩ := RationalProgram.box.mp
        ((RationalProgram.bounded (f:=.input) h).2 _ v)
      change -(M*d) ≤ z at l
      change z ≤ M*d at r
      unfold absI;omega
    have z : absI d = d := Int.natAbs_of_nonneg (Int.le_of_lt p)
    change Jet d x y (M*absI d) .x ∧ Jet d x y (M*absI d) (.k d)
    rw [z]
    have s : absI 0 ≤ M*d := by change 0≤_;omega
    constructor
    · exact ⟨norm hx,norm hy,by rw [edge,Int.mul_one,z];exact t,
        by rw [edge,Int.mul_one,z];exact t,by rw [bend,Int.mul_zero];exact s⟩
    have e : absI d ≤ M*d := by rw [z];exact t
    exact ⟨e,e,by rw [edge,Int.mul_zero];exact s,by rw [edge,Int.mul_zero];exact s,
      by rw [bend,Int.mul_zero];exact s⟩
  | const c =>
    let M := (absI c.v + 1)*absI c.d
    have l : absI c.v + 1 ≤ M := by
      have w : 1≤absI c.d := norm_pos (Int.ne_of_gt c.pos)
      have t := Int.mul_le_mul_of_nonneg_left w (show 0≤absI c.v+1 by have := nonneg c.v;omega)
      rw [Int.mul_one] at t;exact t
    have j : absI c.d ≤ M := by
      have t := Int.mul_le_mul_of_nonneg_right (show 1≤absI c.v+1 by have := nonneg c.v;omega) (nonneg c.d)
      rw [Int.one_mul] at t;exact t
    have s {z : Int} (v : absI z ≤ M) : Jet d x y M (.k z) := by
      have t : absI 0 ≤ M := by change 0≤_;have := nonneg z;omega
      exact ⟨v,v,by rw [edge,Int.mul_zero];exact t,by rw [edge,Int.mul_zero];exact t,
        by rw [bend,Int.mul_zero];exact t⟩
    exact ⟨s (z:=c.v) (by omega),s j⟩
  | sum f g L R =>
    obtain ⟨e,r⟩ := L h.1
    obtain ⟨s,t⟩ := R h.2
    let A := mass a b f * absI (val (compile d f).2 i)
    let B := mass a b g * absI (val (compile d g).2 i)
    have w : 0≤A*B := Int.mul_nonneg e.nonnegative s.nonnegative
    have u : mass a b (.sum f g) * absI (val (compile d (.sum f g)).2 i) = 6*(A*B) := by
      dsimp only [mass,compile,val,A,B];rw [norm_mul];ac_rfl
    dsimp only
    rw [u]
    exact ⟨((e.product t).sum (s.product r)).enlarge
      (show 3*(A*B)+3*(B*A)≤6*(A*B) by rw [Int.mul_comm B A];omega),
      (r.product t).enlarge (show 3*(A*B)≤6*(A*B) by omega)⟩
  | prod f g L R =>
    obtain ⟨e,r⟩ := L h.1
    obtain ⟨s,t⟩ := R h.2
    dsimp only [compile,mass,val]
    rw [norm_mul,show 3*(mass a b f*mass a b g)*
      (absI (val (compile d f).2 i) * absI (val (compile d g).2 i)) =
      3*((mass a b f * absI (val (compile d f).2 i))*
        (mass a b g * absI (val (compile d g).2 i))) by ac_rfl]
    exact ⟨e.product s,r.product t⟩
  | recip n f L =>
    obtain ⟨e,r⟩ := L h.1
    have z := RatioLower (d:=d) (i:=i) (f:=f) h.2.1 (h.2.2 _ ht)
      (compiler_exact h.1 _ ht) (mass_pos h.1)
    exact ⟨r.enlarge z,e.enlarge z⟩

#print axioms mass_pos
#print axioms RatioLower
#print axioms jets
end ReverseResidual1943
