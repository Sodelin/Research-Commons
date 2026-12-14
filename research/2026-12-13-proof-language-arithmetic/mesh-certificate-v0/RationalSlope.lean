import RationalSubinterval
import AccumulationBand
set_option autoImplicit false
namespace RationalMesh
open TaggedAgreement MeshNames RealNames

def average (I : Input) (d x : Nat) (p : List Cell) (hs : 0 < span p) : Fraction :=
  ⟨tagged (grid (I.value d) d) x p, span p * prefixDen (I.value d) d,
    Nat.mul_pos hs (prefixDen_pos _ _)⟩

theorem tagged_mul (f : Nat → Int) (c : Int) (x : Nat) (p : List Cell) :
    tagged (fun j => c * f j) x p = c * tagged f x p := by
  induction p generalizing x with
  | nil => simp [tagged]
  | cons a p ih =>
    simp only [tagged, ih, Int.mul_add]
    congr 1
    ac_rfl

theorem average_close (I : Input) (d x h k cap : Nat) (hd : 0<d)
    (p : List Cell) (hp : valid cap p) (hs : 0<span p)
    (c : Nat) (hc : c≤d)
    (near : ∀ y, x≤y → y≤x+span p → y≤c+h ∧ c≤y+h)
    (budget : k*(I.rate*h)≤d) :
    close k (average I d x p hs) (I.value d c) := by
  let U := prefixDen (I.value d) d
  let H := height I d U
  let f := grid (I.value d) d
  let v := I.value d c
  let S := Int.ofNat (span p)
  let D := Int.ofNat d
  let R := Int.ofNat (I.rate*h)
  let K := Int.ofNat k
  let B := Int.ofNat v.den
  let E := Int.ofNat (I.rate*h*U)
  have toF : H = fun j => D*f j := rfl
  have HH := height_local I d U h hd (Nat.dvd_refl U)
  have band := RationalFTC.tagged_band H (H c) E x cap p hp (fun y a b => by
    obtain ⟨l,r⟩ := near y a b
    have z := HH y c l r
    change -E ≤ H y-H c ∧ H y-H c ≤ E at z
    constructor <;> omega)
  rw [toF,tagged_mul] at band
  change -(S*E)≤D*tagged f x p-S*(D*f c) ∧ D*tagged f x p-S*(D*f c)≤S*E at band
  have B0 : 0≤B := Int.ofNat_zero_le _
  have K0 : 0≤K := Int.ofNat_zero_le _
  have lower := Int.mul_le_mul_of_nonneg_left (c:=K*B) band.1 (Int.mul_nonneg K0 B0)
  have upper := Int.mul_le_mul_of_nonneg_left (c:=K*B) band.2 (Int.mul_nonneg K0 B0)
  have same := grid_readback (I.value d) d c hc
  change f c*B=v.num*Int.ofNat U at same
  let a := average I d x p hs
  have den : denom a v = S*Int.ofNat U*B := by
    unfold denom a average
    simp only [ofMul]
    rfl
  have main : K*B*(D*tagged f x p-S*(D*f c))=D*(K*cross a v) := by
    unfold cross a average
    change K*B*(D*tagged f x p-S*(D*f c)) =
      D*(K*(tagged f x p*B-v.num*Int.ofNat (span p*U)))
    simp only [Int.mul_sub,ofMul]
    congr 1
    · ac_rfl
    · calc
        _ = D*K*S*(f c*B) := by ac_rfl
        _ = _ := by rw [same]; change D*K*S*(v.num*Int.ofNat U) = D*(K*(v.num*(S*Int.ofNat U))); ac_rfl
  rw [main] at lower upper
  have allowance : (K*B)*(S*E) ≤ D*denom a v := by
    have b : K*R≤D := by
      rw [←ofMul]; exact Int.ofNat_le.mpr budget
    have e : E=R*Int.ofNat U := ofMul _ _
    rw [den,e]
    calc
      _ = (K*R)*(S*Int.ofNat U*B) := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right b
        (Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_zero_le _) (Int.ofNat_zero_le _)) B0)
  rw [Int.mul_neg] at lower
  have lo := Int.le_trans (Int.neg_le_neg allowance) lower
  have hi := Int.le_trans upper allowance
  rw [←Int.mul_neg] at lo
  rw [close_view]
  exact ⟨Int.le_of_mul_le_mul_left lo (Int.ofNat_pos.mpr hd),
    Int.le_of_mul_le_mul_left hi (Int.ofNat_pos.mpr hd)⟩

-- Exact secant identity by cross multiplication, no division of reals.
theorem average_is_secant (I : Input) (d x : Nat) (hd : 0<d)
    (p : List Cell) (hs : 0<span p) :
    let a := average I d x p hs
    let b := gridWindow (I.value d) d x hd p
    a.num * Int.ofNat (span p) * Int.ofNat b.den =
      b.num * Int.ofNat d * Int.ofNat a.den := by
  dsimp only [average,gridWindow]
  simp only [ofMul]
  ac_rfl

-- Every fine or coarse partition of a sufficiently short window works.
theorem short_secant (I : Input) (d x k cap : Nat) (hd : 0<d)
    (p : List Cell) (hp : valid cap p) (hs : 0<span p)
    (c : Nat) (hc : c≤d) (left : x≤c) (right : c≤x+span p)
    (budget : k*(I.rate*span p)≤d) :
    close k (average I d x p hs) (I.value d c) := by
  apply average_close I d x (span p) k cap hd p hp hs c hc _ budget
  intro y a b
  constructor <;> omega

theorem close_replace_center (k : Nat) (a b c : Fraction)
    (same : b.num*Int.ofNat c.den=c.num*Int.ofNat b.den)
    (h : close k a b) : close k a c := by
  rw [close_view] at h ⊢
  let B := Int.ofNat b.den
  let C := Int.ofNat c.den
  have c0 : 0≤C := Int.ofNat_zero_le _
  have bp : 0<B := Int.ofNat_pos.mpr b.positive
  have den : C*denom a b=B*denom a c := by unfold denom B C; ac_rfl
  have eq : C*cross a b=B*cross a c := by
    unfold cross
    rw [Int.mul_sub,Int.mul_sub]
    congr 1
    · unfold B C; ac_rfl
    · calc
        _ = (b.num*C)*Int.ofNat a.den := by unfold C; ac_rfl
        _ = _ := by change b.num*C=c.num*B at same; rw [same]; ac_rfl
  have changeScale : C*(Int.ofNat k*cross a b)=B*(Int.ofNat k*cross a c) := by
    calc
      _ = Int.ofNat k*(C*cross a b) := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  have lo := Int.mul_le_mul_of_nonneg_left h.1 c0
  have hi := Int.mul_le_mul_of_nonneg_left h.2 c0
  rw [Int.mul_neg,den,←Int.mul_neg,changeScale] at lo
  rw [den,changeScale] at hi
  exact ⟨Int.le_of_mul_le_mul_left lo bp,Int.le_of_mul_le_mul_left hi bp⟩

-- The normalized sums underlying subApprox satisfy the bound at every stage.
theorem canonical_secant_all_stages (I : Input) (d u h c k n : Nat) (hd : 0<d)
    (hh : 0<h) (hc : c≤d) (left : u≤c) (right : c≤u+h)
    (budget : k*(I.rate*h)≤d) :
    let s := count I n
    close k (average I (d*s) (u*s) (fineCells (h*s))
      (by rw [fine_span]; exact Nat.mul_pos hh (Nat.zero_lt_succ _))) (I.value d c) := by
  let s := count I n
  have sp : 0<s := Nat.zero_lt_succ _
  have dd : 0<d*s := Nat.mul_pos hd sp
  have cs : c*s≤d*s := Nat.mul_le_mul_right _ hc
  apply close_replace_center k _ (I.value (d*s) (c*s))
  · exact I.coherent _ _ _ _ dd hd cs hc (by ac_rfl)
  · apply short_secant I _ _ k 1 dd _ (fine_valid _) _ (c*s) cs
    · exact Nat.mul_le_mul_right _ left
    · rw [fine_span,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ right
    · rw [fine_span,←Nat.mul_assoc I.rate,←Nat.mul_assoc k (I.rate*h)]
      exact Nat.mul_le_mul_right _ budget

#print axioms canonical_secant_all_stages
#print axioms average_close
#print axioms average_is_secant
#print axioms short_secant
end RationalMesh
