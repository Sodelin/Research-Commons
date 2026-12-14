import Init
import Init.Omega
set_option autoImplicit false

namespace RatioHull

structure Entry where
  weight : Int
  num : Int
  den : Int

def numerator : List Entry → Int
  | [] => 0
  | a::xs => a.weight*a.num+numerator xs

def denominator : List Entry → Int
  | [] => 0
  | a::xs => a.weight*a.den+denominator xs

def weightTotal : List Entry → Int
  | [] => 0
  | a::xs => a.weight+weightTotal xs

def fits (L U : Int) (a : Entry) : Prop :=
  0≤a.weight ∧ 0<a.den ∧ L*a.den≤a.num ∧ a.num≤U*a.den

theorem hull_band (L U : Int) (xs : List Entry)
    (h : ∀ e ∈ xs, fits L U e) :
    L*denominator xs≤numerator xs ∧ numerator xs≤U*denominator xs := by
  induction xs with
  | nil => simp only [denominator,numerator,Int.mul_zero]; exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons a xs ih =>
    obtain ⟨w,_,l,u⟩ := h a (List.Mem.head xs)
    obtain ⟨tailL,tailU⟩ := ih (fun e he => h e (List.Mem.tail _ he))
    have h₁ := Int.mul_le_mul_of_nonneg_right l w
    have h₂ := Int.mul_le_mul_of_nonneg_right u w
    have aa : L*a.den*a.weight=L*(a.weight*a.den) := by ac_rfl
    have bb : U*a.den*a.weight=U*(a.weight*a.den) := by ac_rfl
    have cc : a.num*a.weight=a.weight*a.num := Int.mul_comm _ _
    rw [aa,cc] at h₁
    rw [bb,cc] at h₂
    simp only [denominator,numerator,Int.mul_add]
    exact ⟨Int.add_le_add h₁ tailL,Int.add_le_add h₂ tailU⟩

theorem hull_den_nonneg (L U : Int) (xs : List Entry)
    (h : ∀ e ∈ xs, fits L U e) : 0≤denominator xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨w,d,_,_⟩ := h a (List.Mem.head xs)
    exact Int.add_nonneg (Int.mul_nonneg w (Int.le_of_lt d))
      (ih (fun e he => h e (List.Mem.tail _ he)))

theorem hull_den_positive (L U : Int) (xs : List Entry)
    (h : ∀ e ∈ xs, fits L U e) (positive : 0<weightTotal xs) : 0<denominator xs := by
  induction xs with
  | nil => exact False.elim (by change (0:Int)<0 at positive; omega)
  | cons a xs ih =>
    obtain ⟨w,d,_,_⟩ := h a (List.Mem.head xs)
    have hh : ∀ e ∈ xs, fits L U e := fun _ he => h _ (List.Mem.tail _ he)
    by_cases hw : 0<a.weight
    · exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos hw d) (hull_den_nonneg L U xs hh)
    · have ht : 0<weightTotal xs := by change 0<a.weight+weightTotal xs at positive; omega
      exact Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg w (Int.le_of_lt d)) (ih hh ht)

-- A cell is represented by all integer barycentric lifts, allowing every rational point.
def across (f : Int → Int) (lo hi left right : Int) : Int :=
  left*f lo+right*f hi

theorem endpoint_iff (num den : Int → Int) (a b L U : Int)
    (da : 0<den a) (db : 0<den b) :
    (L*den a≤num a ∧ num a≤U*den a ∧ L*den b≤num b ∧ num b≤U*den b) ↔
    (∀ s t : Int, 0≤s → 0≤t → 0<s+t →
      0<across den a b s t ∧
      L*across den a b s t≤across num a b s t ∧
      across num a b s t≤U*across den a b s t) := by
  constructor
  · intro h s t hs ht hp
    let xs : List Entry := [⟨s,num a,den a⟩,⟨t,num b,den b⟩]
    have hv : ∀ e ∈ xs, fits L U e := by
      intro e he
      change e ∈ [⟨s,num a,den a⟩,⟨t,num b,den b⟩] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      cases he with
      | inl h₁ => subst e; exact ⟨hs,da,h.1,h.2.1⟩
      | inr h₂ => subst e; exact ⟨ht,db,h.2.2.1,h.2.2.2⟩
    have q : 0<weightTotal xs := by simpa only [weightTotal,Int.add_zero,xs] using hp
    have p := hull_den_positive L U xs hv q
    have r := hull_band L U xs hv
    simpa only [denominator,numerator,xs,Int.add_zero,across] using
      (show 0<denominator xs ∧ L*denominator xs≤numerator xs ∧ numerator xs≤U*denominator xs
        from ⟨p,r.1,r.2⟩)
  · intro hh
    have l := hh 1 0 (by decide) (by decide) (by decide)
    have r := hh 0 1 (by decide) (by decide) (by decide)
    simp only [across,Int.zero_mul,Int.one_mul,Int.add_zero,Int.zero_add] at l r
    exact ⟨l.2.1,l.2.2,r.2.1,r.2.2⟩

theorem affine_blend (u v a b s t : Int) :
    across (fun x => u*x+v) a b s t=u*(s*a+t*b)+(s+t)*v := by
  unfold across
  simp only [Int.mul_add,Int.add_mul]
  have p : s*(u*a)=u*(s*a) := by ac_rfl
  have q : t*(u*b)=u*(t*b) := by ac_rfl
  rw [p,q]
  omega

theorem affine_fractional_endpoint_iff (na nb da db a b lo hi : Int)
    (h₁ : 0<da*a+db) (h₂ : 0<da*b+db) :
    (lo*(da*a+db)≤na*a+nb ∧ na*a+nb≤hi*(da*a+db) ∧
      lo*(da*b+db)≤na*b+nb ∧ na*b+nb≤hi*(da*b+db)) ↔
      (∀ s t : Int, 0≤s → 0≤t → 0<s+t →
        0<da*(s*a+t*b)+(s+t)*db ∧
        lo*(da*(s*a+t*b)+(s+t)*db)≤na*(s*a+t*b)+(s+t)*nb ∧
        na*(s*a+t*b)+(s+t)*nb≤hi*(da*(s*a+t*b)+(s+t)*db)) := by
  simpa only [affine_blend] using
    endpoint_iff (fun x => na*x+nb) (fun x => da*x+db) a b lo hi h₁ h₂

theorem quotient_slope_correlation (f q d h v w : Int) :
    w-f*(v-q)-d*h*v = w+f*q-(f+d*h)*v := by
  simp only [Int.mul_sub,Int.add_mul]
  omega


def slopeNum (f q d h w v : Int) : Int := w+f*q-(f+d*h)*v
def slopeDen (q₀ h v : Int) : Int := q₀+h*v
def bracket (L U N D : Int) : Prop := L*D≤N ∧ N≤U*D

theorem quotient_four_corner_band (f q d h q₀ L U v₀ v₁ w₀ w₁ : Int)
    (a b c e : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (he : 0≤e)
    (hp : 0<a+b) (hr : 0<c+e)
    (dv₀ : 0<slopeDen q₀ h v₀) (dv₁ : 0<slopeDen q₀ h v₁)
    (g₀₀ : bracket L U (slopeNum f q d h w₀ v₀) (slopeDen q₀ h v₀))
    (g₁₀ : bracket L U (slopeNum f q d h w₁ v₀) (slopeDen q₀ h v₀))
    (g₀₁ : bracket L U (slopeNum f q d h w₀ v₁) (slopeDen q₀ h v₁))
    (g₁₁ : bracket L U (slopeNum f q d h w₁ v₁) (slopeDen q₀ h v₁)) :
    let V := a*v₀+b*v₁
    let W := c*w₀+e*w₁
    let N := (a+b)*W+(c+e)*((a+b)*(f*q)-(f+d*h)*V)
    let D := (c+e)*((a+b)*q₀+h*V)
    0<D ∧ bracket L U N D := by
  let p := a+b
  let r := c+e
  let V := a*v₀+b*v₁
  let W := c*w₀+e*w₁
  let k := f+d*h
  let e₀ : Entry := ⟨a*c,slopeNum f q d h w₀ v₀,slopeDen q₀ h v₀⟩
  let e₁ : Entry := ⟨a*e,slopeNum f q d h w₁ v₀,slopeDen q₀ h v₀⟩
  let e₂ : Entry := ⟨b*c,slopeNum f q d h w₀ v₁,slopeDen q₀ h v₁⟩
  let e₃ : Entry := ⟨b*e,slopeNum f q d h w₁ v₁,slopeDen q₀ h v₁⟩
  let xs := [e₀,e₁,e₂,e₃]
  have valid : ∀ z ∈ xs, fits L U z := by
    intro z hz
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with l|l|l|l
    · subst z; exact ⟨Int.mul_nonneg ha hc,dv₀,g₀₀.1,g₀₀.2⟩
    · subst z; exact ⟨Int.mul_nonneg ha he,dv₀,g₁₀.1,g₁₀.2⟩
    · subst z; exact ⟨Int.mul_nonneg hb hc,dv₁,g₀₁.1,g₀₁.2⟩
    · subst z; exact ⟨Int.mul_nonneg hb he,dv₁,g₁₁.1,g₁₁.2⟩
  have wt : weightTotal xs=p*r := by
    simp only [weightTotal,xs,e₀,e₁,e₂,e₃,p,r,Int.add_zero,Int.mul_add,Int.add_mul]
    omega
  have ne : numerator xs=p*W+r*(p*(f*q)-k*V) := by
    simp only [numerator,xs,e₀,e₁,e₂,e₃,slopeNum,p,r,V,W,k,Int.add_zero]
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  have de : denominator xs=r*(p*q₀+h*V) := by
    simp only [denominator,xs,e₀,e₁,e₂,e₃,slopeDen,p,r,V,Int.add_zero]
    simp only [Int.mul_add,Int.add_mul]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  have hD := hull_den_positive L U xs valid (by rw [wt]; exact Int.mul_pos hp hr)
  have hN := hull_band L U xs valid
  rw [de] at hD
  rw [de,ne] at hN
  exact ⟨hD,hN⟩

#print axioms quotient_four_corner_band
#print axioms hull_band
#print axioms affine_fractional_endpoint_iff
#print axioms quotient_slope_correlation
end RatioHull
