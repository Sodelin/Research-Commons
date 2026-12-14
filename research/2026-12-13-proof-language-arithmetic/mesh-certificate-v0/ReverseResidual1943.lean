import RationalModulus
import Init.Omega
set_option autoImplicit false

namespace ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form)

inductive Poly where
  | x
  | k (z : Int)
  | sum (p q : Poly)
  | prod (p q : Poly)

def val : Poly → Int → Int
  | .x, x => x
  | .k c, _ => c
  | .sum p q, x => val p x+val q x
  | .prod p q, x => val p x*val q x

def edge : Poly → Int → Int → Int
  | .x, _, _ => 1
  | .k _, _, _ => 0
  | .sum p q, x,y => edge p x y+edge q x y
  | .prod p q, x,y => edge p x y*val q y+val p x*edge q x y

def bend : Poly → Int → Int → Int
  | .x, _, _ => 0
  | .k _, _, _ => 0
  | .sum p q, x,y => bend p x y+bend q x y
  | .prod p q, x,y =>
      bend p x y*val q y+edge p x x*edge q x y+val p x*bend q x y

private theorem prodDiff (u v U V : Int) :
    U*V-u*v=(U-u)*V+u*(V-v) := by
  simp only [Int.sub_mul,Int.mul_sub]
  omega

private theorem pullSum (k a b c : Int) :
    (k*a)*b+k*c=k*(a*b+c) := by rw [Int.mul_add, Int.mul_assoc]

theorem edge_exact (p : Poly) (x y : Int) : val p y-val p x=(y-x)*edge p x y := by
  induction p with
  | x => simp [val,edge]
  | k c => simp [val,edge]
  | sum p q hp hq =>
    simp only [val,edge,Int.mul_add,←hp,←hq]
    omega
  | prod p q hp hq =>
    simp only [val,edge]
    rw [prodDiff,hp,hq,Int.mul_comm (val p x) ((y-x)*edge q x y)]
    rw [Int.mul_assoc _ (edge q x y),pullSum]
    ac_rfl

theorem bend_exact (p : Poly) (x y : Int) :
    edge p x y-edge p x x=(y-x)*bend p x y := by
  induction p with
  | x => simp [edge,bend]
  | k c => simp [edge,bend]
  | sum p q hp hq =>
    simp only [edge,bend,Int.mul_add,←hp,←hq]
    omega
  | prod p q hp hq =>
    simp only [edge,bend]
    have a := prodDiff (edge p x x) (val q x) (edge p x y) (val q y)
    have b := edge_exact q x y
    have c := Int.mul_sub (val p x) (edge q x y) (edge q x x)
    rw [hp,b] at a
    rw [hq] at c
    have l : edge p x y*val q y+val p x*edge q x y-(edge p x x*val q x+val p x*edge q x x) =
        (edge p x y*val q y-edge p x x*val q x)+(val p x*edge q x y-val p x*edge q x x) := by omega
    rw [l,a,←c]
    simp only [Int.mul_add]
    ac_rfl

def compile (d : Int) : Form → Poly × Poly
  | .input => (.x,.k d)
  | .const c => (.k c.v,.k c.d)
  | .sum p q =>
    let (a,b) := compile d p
    let (c,e) := compile d q
    (.sum (.prod a e) (.prod c b),.prod b e)
  | .prod p q =>
    let (a,b) := compile d p
    let (c,e) := compile d q
    (.prod a c,.prod b e)
  | .recip _ p => let (a,b) := compile d p; (b,a)

def numerator (p q : Poly) (x y : Int) :=
  edge p x y*val q x-val p x*edge q x y

def correction (p q : Poly) (x y : Int) :=
  bend p x y*val q x-val p x*bend q x y

theorem increment (p q : Poly) (x y : Int) :
    val p y*val q x-val p x*val q y=(y-x)*numerator p q x y := by
  have a := edge_exact p x y
  have b := edge_exact q x y
  unfold numerator
  rw [Int.mul_sub]
  rw [Int.mul_comm (val p x) (edge q x y),←Int.mul_assoc,←Int.mul_assoc,←a,←b]
  simp only [Int.sub_mul]
  rw [Int.mul_comm (val q y) (val p x),Int.mul_comm (val q x) (val p x)]
  omega

theorem numerator_shift (p q : Poly) (x y : Int) :
    numerator p q x y-numerator p q x x=(y-x)*correction p q x y := by
  have a := bend_exact p x y
  have b := bend_exact q x y
  unfold numerator correction
  rw [Int.mul_sub]
  rw [Int.mul_comm (val p x) (bend q x y),←Int.mul_assoc,←Int.mul_assoc,←a,←b]
  simp only [Int.sub_mul]
  rw [Int.mul_comm (edge q x y) (val p x),Int.mul_comm (edge q x x) (val p x)]
  omega

-- The displayed exact integer residue clears all three rational denominators.
-- On common input grid d, the derivative w.r.t. x/d is
-- d * numerator p q x x / (val q x)^2.
theorem quotient_remainder (p q : Poly) (x y : Int) :
    (val p y*val q x-val p x*val q y)*val q x-(y-x)*numerator p q x x*val q y =
    ((y-x)*(y-x))*(correction p q x y*val q x-numerator p q x x*edge q x y) := by
  have a := increment p q x y
  have b := numerator_shift p q x y
  have c := edge_exact q x y
  rw [a,Int.mul_assoc,Int.mul_assoc,←Int.mul_sub]
  have h : numerator p q x y*val q x-numerator p q x x*val q y =
      (numerator p q x y-numerator p q x x)*val q x-
        numerator p q x x*(val q y-val q x) := by
    simp only [Int.sub_mul,Int.mul_sub]
    omega
  rw [h,b,c,Int.mul_comm (numerator p q x x) ((y-x)*edge q x y)]
  rw [Int.mul_assoc (y-x) (edge q x y),Int.mul_comm (edge q x y) (numerator p q x x),
    Int.mul_assoc (y-x) (correction p q x y),←Int.mul_sub,Int.mul_assoc]

#print axioms edge_exact
#print axioms bend_exact
#print axioms increment
#print axioms quotient_remainder

open RationalProgram (Safe eval Away inv inv_exact)
open PoleFixture (In)
open AdjacentSplice (Same)

def readPair (pq : Poly × Poly) (x : Int) (z : Value) : Prop :=
  val pq.1 x*z.d=z.v*val pq.2 x ∧ val pq.2 x≠0

private theorem plus_pair (a b c d : Int) (u v : Value)
    (hu : a*u.d=u.v*b) (hv : c*v.d=v.v*d) :
    (a*d+c*b)*(EndpointMotion.add u v).d=(EndpointMotion.add u v).v*(b*d) := by
  change (a*d+c*b)*(u.d*v.d)=(u.v*v.d+v.v*u.d)*(b*d)
  simp only [Int.add_mul]
  congr 1
  · calc
      a*d*(u.d*v.d) = (a*u.d)*(d*v.d) := by ac_rfl
      _ = u.v*v.d*(b*d) := by rw [hu]; ac_rfl
  · calc
      c*b*(u.d*v.d) = (c*v.d)*(b*u.d) := by ac_rfl
      _ = v.v*u.d*(b*d) := by rw [hv]; ac_rfl

private theorem mult_pair (a b c d : Int) (u v : Value)
    (hu : a*u.d=u.v*b) (hv : c*v.d=v.v*d) :
    (a*c)*(RealLinear.mul u v).d=(RealLinear.mul u v).v*(b*d) := by
  change a*c*(u.d*v.d)=u.v*v.v*(b*d)
  calc
    _ = (a*u.d)*(c*v.d) := by ac_rfl
    _ = _ := by rw [hu,hv]; ac_rfl

private theorem inv_pair (a b n : Int) (u : Value)
    (hu : a*u.d=u.v*b) (hb : b≠0) (hn : 0<n) (h : Away n u) :
    b*(inv u).d=(inv u).v*a ∧ a≠0 := by
  have v := inv_exact hn h
  change u.v*(inv u).v*1=1*(u.d*(inv u).d) at v
  simp only [Int.mul_one,Int.one_mul] at v
  have hz : u.v≠0 := by
    intro ez
    rcases h with h|h
    · rw [ez,Int.mul_zero] at h
      have hp := u.pos
      omega
    · rw [ez,Int.neg_zero,Int.mul_zero] at h
      have hp := u.pos
      omega
  refine ⟨Int.eq_of_mul_eq_mul_right (Int.ne_of_gt u.pos) ?_,?_⟩
  · calc
      b*(inv u).d*u.d = b*(u.d*(inv u).d) := by ac_rfl
      _ = (u.v*b)*(inv u).v := by rw [←v]; ac_rfl
      _ = (inv u).v*a*u.d := by rw [←hu]; ac_rfl
  · intro ha
    have hnz := Int.mul_ne_zero hz hb
    apply hnz
    rw [←hu,ha,Int.zero_mul]

theorem compiler_exact {a b : Value} {f : Form} (safe : Safe a b f)
    (x : Value) (inside : In a b x) : readPair (compile x.d f) x.v (eval f x) := by
  induction f with
  | input => exact ⟨rfl,Int.ne_of_gt x.pos⟩
  | const c => exact ⟨rfl,Int.ne_of_gt c.pos⟩
  | sum p q hp hq =>
    obtain ⟨lp,ln⟩ := hp safe.1
    obtain ⟨qp,qn⟩ := hq safe.2
    exact ⟨plus_pair _ _ _ _ _ _ lp qp,Int.mul_ne_zero ln qn⟩
  | prod p q hp hq =>
    obtain ⟨lp,ln⟩ := hp safe.1
    obtain ⟨qp,qn⟩ := hq safe.2
    exact ⟨mult_pair _ _ _ _ _ _ lp qp,Int.mul_ne_zero ln qn⟩
  | recip n p hp =>
    obtain ⟨pl,pn⟩ := hp safe.1
    exact inv_pair _ _ n _ pl pn safe.2.1 (safe.2.2 x inside)

theorem program_exact_remainder (f : Form) (d x y : Int) :
    let r := compile d f
    (val r.1 y*val r.2 x-val r.1 x*val r.2 y)*val r.2 x-
      (y-x)*numerator r.1 r.2 x x*val r.2 y =
    ((y-x)*(y-x))*(correction r.1 r.2 x y*val r.2 x-
      numerator r.1 r.2 x x*edge r.2 x y) :=
  quotient_remainder _ _ _ _

#print axioms compiler_exact
#print axioms program_exact_remainder


abbrev Raw := Int × Int

def rawSame (a b : Raw) := a.1*b.2=b.1*a.2
def rawAdd (a b : Raw) : Raw := (a.1*b.2+b.1*a.2,a.2*b.2)
def rawIncrement (a b : Raw) : Raw := (b.1*a.2-a.1*b.2,a.2*b.2)

private theorem raw_trans {a b c : Raw} (hn : b.2≠0)
    (e : rawSame a b) (f : rawSame b c) : rawSame a c := by
  unfold rawSame at *
  apply Int.eq_of_mul_eq_mul_right hn
  calc
    a.1*c.2*b.2 = (a.1*b.2)*c.2 := by ac_rfl
    _ = (b.1*c.2)*a.2 := by rw [e];ac_rfl
    _ = c.1*a.2*b.2 := by rw [f];ac_rfl

private theorem raw_add_right (a : Raw) {b c : Raw}
    (w : rawSame b c) : rawSame (rawAdd a b) (rawAdd a c) := by
  unfold rawSame rawAdd at *
  simp only [Int.add_mul]
  congr 1
  · ac_rfl
  · calc
      b.1*a.2*(a.2*c.2) = (b.1*c.2)*(a.2*a.2) := by ac_rfl
      _ = c.1*a.2*(a.2*b.2) := by rw [w]; ac_rfl

private theorem raw_splice (a b c : Raw) :
    rawSame (rawAdd (rawIncrement a b) (rawIncrement b c)) (rawIncrement a c) := by
  unfold rawSame rawAdd rawIncrement
  dsimp only
  have h : (b.1*a.2-a.1*b.2)*(b.2*c.2)+(c.1*b.2-b.1*c.2)*(a.2*b.2) =
      (c.1*a.2-a.1*c.2)*(b.2*b.2) := by
    simp only [Int.sub_mul]
    have m₁ : b.1*a.2*(b.2*c.2)=b.1*c.2*(a.2*b.2) := by ac_rfl
    have m₂ : a.1*b.2*(b.2*c.2)=a.1*c.2*(b.2*b.2) := by ac_rfl
    have m₃ : c.1*b.2*(a.2*b.2)=c.1*a.2*(b.2*b.2) := by ac_rfl
    rw [m₁,m₂,m₃]
    omega
  rw [h]
  ac_rfl

def rawLast (a : Raw) : List Raw → Raw
  | [] => a
  | b::t => rawLast b t

-- Exact finite path sums only; no real accumulation function is supplied.
def rawPath (a : Raw) : List Raw → Raw
  | [] => (0,1)
  | b::t => rawAdd (rawIncrement a b) (rawPath b t)

theorem raw_recovery (a : Raw) (xs : List Raw) (ha : a.2≠0)
    (guards : ∀ b ∈ xs, b.2≠0) :
    (rawLast a xs).2≠0 ∧ rawSame (rawPath a xs) (rawIncrement a (rawLast a xs)) := by
  induction xs generalizing a with
  | nil => simp [rawLast,rawPath,rawSame,rawIncrement,ha]
  | cons b t ih =>
    have hb := guards b (by simp)
    obtain ⟨hl,eq⟩ := ih b hb (fun p hp => guards p (by simp [hp]))
    refine ⟨hl,?_⟩
    have nz : (rawAdd (rawIncrement a b) (rawIncrement b (rawLast b t))).2≠0 :=
      Int.mul_ne_zero (Int.mul_ne_zero ha hb) (Int.mul_ne_zero hb hl)
    exact raw_trans nz (raw_add_right (rawIncrement a b) eq) (raw_splice a b (rawLast b t))

def projective (f : Form) (x : Value) : Raw :=
  (val (compile x.d f).1 x.v,val (compile x.d f).2 x.v)

theorem evaluated_path {a b : Value} {f : Form} (safe : Safe a b f)
    (x : Value) (hx : In a b x) (xs : List Value) (inside : ∀ z ∈ xs, In a b z) :
    rawSame (rawPath (projective f x) (xs.map (projective f)))
      (rawIncrement (projective f x) (rawLast (projective f x) (xs.map (projective f)))) := by
  exact (raw_recovery _ _ (compiler_exact safe x hx).2 (by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact (compiler_exact safe z (inside z hz)).2)).2

#print axioms raw_recovery
#print axioms evaluated_path


private theorem raw_refl (a : Raw) : rawSame a a := rfl
private theorem raw_symm {a b : Raw} (h : rawSame a b) : rawSame b a := Eq.symm h

private theorem discreet (x y : Value)
    (nt : ∀ k : Int, 0<k → MovingWindow.Near k x y) : Same x y := by
  change x.v*y.d=y.v*x.d
  have kpos := Int.mul_pos x.pos y.pos
  have a := nt (x.d*y.d) kpos
  by_cases e : x.v*y.d≤y.v*x.d
  · apply Int.le_antisymm e
    by_cases h : y.v*x.d≤x.v*y.d
    · exact h
    · exfalso
      apply a.1
      change x.d*y.d≤(x.d*y.d)*(y.v*x.d-x.v*y.d)
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
        (show 1≤y.v*x.d-x.v*y.d by omega) (Int.le_of_lt kpos)
  · exfalso
    apply a.2
    change y.d*x.d≤(x.d*y.d)*(x.v*y.d-y.v*x.d)
    rw [Int.mul_comm y.d x.d]
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
      (show 1≤x.v*y.d-y.v*x.d by omega) (Int.le_of_lt kpos)

theorem safe_same {a b : Value} {f : Form} (safe : Safe a b f)
    {x y : Value} (hx : In a b x) (hy : In a b y) (eq : Same x y) :
    Same (eval f x) (eval f y) := by
  apply discreet
  intro k hk
  obtain ⟨_,modulus⟩ := RationalProgram.modulus safe hk
  apply modulus x y hx hy
  change x.v*y.d=y.v*x.d at eq
  constructor
  · intro hn
    unfold RelationalTail.Sep at hn
    rw [eq,Int.sub_self,Int.mul_zero] at hn
    exact Int.not_le.mpr (Int.mul_pos x.pos y.pos) hn
  · intro hn
    unfold RelationalTail.Sep at hn
    rw [eq,Int.sub_self,Int.mul_zero] at hn
    exact Int.not_le.mpr (Int.mul_pos y.pos x.pos) hn

theorem projective_same {a b : Value} {f : Form} (safe : Safe a b f)
    {x y : Value} (hx : In a b x) (hy : In a b y) (eq : Same x y) :
    rawSame (projective f x) (projective f y) := by
  have xval := compiler_exact safe x hx
  have yval := compiler_exact safe y hy
  let u : Raw := ((eval f x).v,(eval f x).d)
  let v : Raw := ((eval f y).v,(eval f y).d)
  exact raw_trans (b:=u) (Int.ne_of_gt (eval f x).pos) xval.1
    (raw_trans (b:=v) (Int.ne_of_gt (eval f y).pos)
      (safe_same safe hx hy eq) (raw_symm yval.1))

private theorem incr_congr {a a' b b' : Raw}
    (l : rawSame a a') (r : rawSame b b') :
    rawSame (rawIncrement a b) (rawIncrement a' b') := by
  unfold rawSame at l r
  unfold rawSame rawIncrement
  simp only [Int.sub_mul]
  congr 1
  · calc
      _ = (b.1*b'.2)*(a.2*a'.2) := by ac_rfl
      _ = _ := by rw [r]; ac_rfl
  · calc
      _ = (a.1*a'.2)*(b.2*b'.2) := by ac_rfl
      _ = _ := by rw [l]; ac_rfl

theorem arbitrary_seam {a b : Value} {f : Form} (safe : Safe a b f)
    {l m m' r : Value} (hl : In a b l) (hm : In a b m)
    (hm' : In a b m') (hr : In a b r) (seam : Same m m') :
    rawSame (rawAdd (rawIncrement (projective f l) (projective f m))
        (rawIncrement (projective f m') (projective f r)))
      (rawIncrement (projective f l) (projective f r)) := by
  have e := incr_congr (projective_same safe hm' hm seam.symm)
    (raw_refl (projective f r))
  have nl := (compiler_exact safe l hl).2
  have nm := (compiler_exact safe m hm).2
  have nr := (compiler_exact safe r hr).2
  exact raw_trans (Int.mul_ne_zero (Int.mul_ne_zero nl nm) (Int.mul_ne_zero nm nr))
    (raw_add_right _ e) (raw_splice (projective f l) (projective f m) (projective f r))

#print axioms safe_same
#print axioms arbitrary_seam

end ReverseResidual1943
