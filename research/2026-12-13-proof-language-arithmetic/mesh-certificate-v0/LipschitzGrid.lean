import UniformCellPlan
set_option autoImplicit false
namespace LipschitzGrid
open ModulusZone

def gap (a b : Value) : Int := b.v*a.d-a.v*b.d
def width (a b : Value) : Int := a.d*b.d

-- Integer L is a Lipschitz envelope for this rationally represented
-- density on the unit interval. The certificate has no division.
def Rate (f : Value → Value) (L : Int) : Prop :=
  ∀ a b, 0≤a.v → b.v≤b.d → 0≤gap a b →
  let C := L*gap a b*width (f a) (f b);
  gap (f a) (f b)*width a b ≤ C ∧ -gap (f a) (f b)*width a b ≤ C

theorem local_bound (f : Value → Value) (L S : Int) (hS : 0<S)
    (rate : Rate f L) (a b : Value) (al : 0≤a.v) (bu : b.v≤b.d)
    (forward : 0≤gap a b) (short : (4*S*L+1)*gap a b<width a b) :
    fineStep S (f a) (f b) := by
  have h4 : 0≤4*S := Int.le_of_lt (Int.mul_pos (by decide) hS)
  have h1 : 0<width a b := Int.mul_pos a.pos b.pos
  have h2 : 0<width (f a) (f b) := Int.mul_pos (f a).pos (f b).pos
  have tame : (4*S*L)*gap a b≤width a b := by
    rw [Int.add_mul,Int.one_mul] at short
    omega
  have target (z : Int) (hz : z*width a b≤L*gap a b*width (f a) (f b)) :
      4*S*z≤width (f a) (f b) := by
    have q := Int.mul_le_mul_of_nonneg_left hz h4
    have p := Int.mul_le_mul_of_nonneg_right tame (Int.le_of_lt h2)
    have w : ((4*S)*z)*width a b ≤ width (f a) (f b)*width a b := by
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at q p ⊢
      exact Int.le_trans q p
    exact Int.le_of_mul_le_mul_right w h1
  obtain ⟨pos,neg⟩ := rate a b al bu forward
  have hi := target _ pos
  have lo := target _ neg
  rw [Int.mul_neg] at lo
  unfold width gap at hi lo
  unfold fineStep
  dsimp only
  exact ⟨by omega,hi⟩

def mesh (L k : Int) : Int := 4*stock k*L+2

-- At every positive request k, construct the grid size from L instead
-- of supplying an external mesh witness or approximate tag oracle.
theorem choose_grid (f : Value → Value) (L k : Int) (hL : 0≤L) (hk : 0<k)
    (rate : Rate f L) :
    let N := mesh L k;
    let hN : 0<N := by
      change 0<mesh L k
      unfold mesh stock
      have p : 0≤4*(6*k+1)*L :=
        Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) hL
      omega;
    ∀ i, 0≤i → i<N →
    let z := output (stock k) (by unfold stock;omega) (f (leftTag N hN i));
    3*k*((z.U+z.E)-(z.L-z.E))<z.Q ∧
    ∀ v : Value, i*v.d≤v.v*N → v.v*N≤(i+1)*v.d → InBand z (f v) := by
  let S := stock k
  let m := 4*S*L+1
  have hs : 0<S := by unfold S stock; omega
  have hm : 0<m := by
    have p := Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤4 by decide) (Int.le_of_lt hs)) hL
    unfold m
    omega
  have hlt : m<mesh L k := by unfold mesh m S; omega
  have hn : 0<mesh L k := Int.lt_trans hm hlt
  apply full_grid f k m (mesh L k) hk hm hlt (fun i => f (leftTag (mesh L k) hn i))
  · intro i il ir
    unfold fineStep
    rw [Int.sub_self,Int.mul_zero]
    have nn := Int.mul_nonneg (Int.le_of_lt ((f (leftTag (mesh L k) hn i)).pos))
      (Int.le_of_lt ((f (leftTag (mesh L k) hn i)).pos))
    exact ⟨by omega,nn⟩
  · exact local_bound f L S hs rate

-- Same rational input, different positive-denominator presentations:
-- a rate certificate forbids a change in output rational value.
theorem representation (f : Value → Value) (L : Int) (rate : Rate f L)
    (a b : Value) (al : 0≤a.v) (bu : b.v≤b.d)
    (same : gap a b=0) : gap (f a) (f b)=0 := by
  obtain ⟨p,q⟩ := rate a b al bu (by rw [same]; exact Int.le_refl _)
  have h : 0<width a b := Int.mul_pos a.pos b.pos
  rw [same,Int.mul_zero,Int.zero_mul] at p q
  have u := Int.le_of_mul_le_mul_right (show gap (f a) (f b)*width a b≤0*width a b by
    rwa [Int.zero_mul]) h
  have v := Int.le_of_mul_le_mul_right (show -gap (f a) (f b)*width a b≤0*width a b by
    rwa [Int.zero_mul]) h
  omega

def affine (A B : Int) (x : Value) : Value :=
  ⟨A*x.v+B*x.d,x.d,x.pos⟩

theorem affine_rate (A B L : Int) (lo : -L≤A) (hi : A≤L) : Rate (affine A B) L := by
  intro a b al bu forward
  have e : gap (affine A B a) (affine A B b)=A*gap a b := by
    simp only [gap,affine,Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm]
    omega
  have nn := Int.le_of_lt (Int.mul_pos a.pos b.pos)
  have h := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hi forward) nn
  have j := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right (show -A≤L by omega) forward) nn
  rw [Int.neg_mul] at j
  have g : -(A*gap a b)*width a b≤L*gap a b*width a b := j
  rw [e]
  exact ⟨h,g⟩

#print axioms affine_rate
#print axioms representation
#print axioms local_bound
#print axioms choose_grid
end LipschitzGrid
