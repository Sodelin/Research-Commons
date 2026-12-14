import RawSecants
set_option autoImplicit false
namespace RationalMesh
open TaggedAgreement MeshNames RealNames

-- Only the selected tags need satisfy the two-sided bound.
def TagBand (F : Nat → Int) (center E : Int) (x : Nat) : List Cell → Prop
  | [] => True
  | a::p => (center-E≤F (x+a.2) ∧ F (x+a.2)≤center+E) ∧
      TagBand F center E (x+a.1) p

theorem sum_tag_band (F : Nat → Int) (center E : Int) (x : Nat) (p : List Cell)
    (h : TagBand F center E x p) :
    -(Int.ofNat (span p)*E)≤tagged F x p-Int.ofNat (span p)*center ∧
      tagged F x p-Int.ofNat (span p)*center≤Int.ofNat (span p)*E := by
  induction p generalizing x with
  | nil => simp [span,tagged]
  | cons a p ih =>
    obtain ⟨here,tail⟩ := h
    have tailBound := ih (x+a.1) tail
    have lo := Int.mul_le_mul_of_nonneg_left (c:=Int.ofNat a.1) here.1 (Int.ofNat_zero_le _)
    have hi := Int.mul_le_mul_of_nonneg_left (c:=Int.ofNat a.1) here.2 (Int.ofNat_zero_le _)
    rw [Int.mul_sub] at lo
    rw [Int.mul_add] at hi
    simp only [span,tagged]
    rw [show Int.ofNat (a.1+span p)=Int.ofNat a.1+Int.ofNat (span p) from Int.natCast_add _ _]
    simp only [Int.add_mul]
    constructor <;> omega

def rawSamplerSlope (f : Nat → Fraction) (d x : Nat) (p : List Cell)
    (hs : 0<span p) : Fraction :=
  ⟨tagged (grid f d) x p, span p*prefixDen f d,
    Nat.mul_pos hs (prefixDen_pos _ _)⟩

-- At a given precision, clear denominators before checking the local tags.
theorem slope_from_tag_receipts (f : Nat → Fraction) (d x k : Nat)
    (p : List Cell) (hs : 0<span p) (v : Fraction)
    (h : TagBand
      (fun j => Int.ofNat k * (grid f d j * Int.ofNat v.den))
      (Int.ofNat k * (v.num * Int.ofNat (prefixDen f d)))
      (Int.ofNat (prefixDen f d)*Int.ofNat v.den) x p) :
    close k (rawSamplerSlope f d x p hs) v := by
  let F := grid f d
  let K := Int.ofNat k
  let B := Int.ofNat v.den
  let U := Int.ofNat (prefixDen f d)
  let S := Int.ofNat (span p)
  let a := rawSamplerSlope f d x p hs
  have h' : TagBand (fun j => (K*B)*F j) (K*(v.num*U)) (U*B) x p := by
    have e : (fun j => K*(F j*B)) = (fun j => (K*B)*F j) := by
      funext j; ac_rfl
    change TagBand (fun j => K*(F j*B)) (K*(v.num*U)) (U*B) x p at h
    rwa [e] at h
  have z := sum_tag_band _ _ _ _ _ h'
  rw [tagged_mul] at z
  have den : S*(U*B)=denom a v := by
    simp only [denom,a,rawSamplerSlope,ofMul]
    change S*(U*B)=(S*U)*B
    ac_rfl
  have err : (K*B)*tagged F x p-S*(K*(v.num*U))=K*cross a v := by
    unfold cross a rawSamplerSlope
    change (K*B)*tagged F x p-S*(K*(v.num*U)) =
      K*(tagged F x p*B-v.num*Int.ofNat (span p*prefixDen f d))
    rw [Int.mul_sub,ofMul]
    change _ = K*(tagged F x p*B)-K*(v.num*(S*U))
    congr 1 <;> ac_rfl
  rw [den,err] at z
  exact (close_view k a v).mpr z

theorem prefix_slope_from_tag_receipts
    (f : Nat → Fraction) (d k : Nat) (pre p : List Cell) (hs : 0<span p)
    (v : Fraction)
    (h : TagBand
      (fun j => Int.ofNat k * (grid f d j * Int.ofNat v.den))
      (Int.ofNat k * (v.num * Int.ofNat (prefixDen f d)))
      (Int.ofNat (prefixDen f d)*Int.ofNat v.den) (span pre) p) :
    close k
      ⟨tagged (grid f d) 0 (pre++p)-tagged (grid f d) 0 pre,
        span p*prefixDen f d,Nat.mul_pos hs (prefixDen_pos _ _)⟩ v := by
  have q := slope_from_tag_receipts f d (span pre) k p hs v h
  unfold rawSamplerSlope at q
  rwa [tagged_append,Nat.zero_add,show
      tagged (grid f d) 0 pre + tagged (grid f d) (span pre) p -
        tagged (grid f d) 0 pre = tagged (grid f d) (span pre) p by omega]

#print axioms prefix_slope_from_tag_receipts
#print axioms slope_from_tag_receipts
end RationalMesh
