import Init
import Init.Omega
set_option autoImplicit false

namespace QuotientReceipts

def remainder (base next tangent h : Int) : Int := next-base-tangent*h

-- Clear Q(x) and Q(t)^2; no division or differentiation theorem is assumed.
theorem quotient_remainder (P₀ P₁ Q₀ Q₁ dP dQ h : Int) :
    P₁*(Q₀*Q₀)-P₀*Q₁*Q₀-(dP*Q₀-P₀*dQ)*h*Q₁ =
    remainder P₀ P₁ dP h*(Q₀*Q₀) -
      P₀*remainder Q₀ Q₁ dQ h*Q₀ -
      (dP*Q₀-P₀*dQ)*h*(Q₁-Q₀) := by
  unfold remainder
  simp only [Int.mul_sub,Int.sub_mul]
  have a : P₀*(Q₀*Q₀)=P₀*Q₀*Q₀ := by ac_rfl
  have b : dP*h*(Q₀*Q₀)=dP*Q₀*h*Q₀ := by ac_rfl
  have c : P₀*(dQ*h)*Q₀=P₀*dQ*h*Q₀ := by ac_rfl
  rw [a,b,c]
  omega

theorem square_difference (x t : Int) :
    x*x-t*t=(x-t)*(x+t) := by
  simp only [Int.mul_add,Int.sub_mul]
  rw [Int.mul_comm x t]
  omega

theorem square_remainder (x t : Int) :
    remainder (1+t*t) (1+x*x) (2*t) (x-t)=(x-t)*(x-t) := by
  unfold remainder
  simp only [Int.mul_sub,Int.sub_mul]
  rw [Int.mul_comm x t]
  have a : 2*t*x=2*(t*x) := by ac_rfl
  have b : 2*t*t=2*(t*t) := by ac_rfl
  rw [a,b]
  omega

-- Exact rational model in integer-scaled coordinates for x/(1+x²).
-- The anchor numerator of its proposed derivative is D²-X².
theorem reciprocal_quadratic_local (D X T : Int) :
    let Q₀ := D*D+T*T
    let Q₁ := D*D+X*X
    let H := X-T
    X*(Q₀*Q₀)-T*Q₁*Q₀-((D*D-T*T)*H)*Q₁ =
      -(T*Q₀+(D*D-T*T)*(X+T))*(H*H) := by
  dsimp only
  let h := X-T
  let E := D*D+T*T
  let G := D*D-T*T
  have g : E-T*(2*T)=G := by
    unfold E G
    have k : T*(2*T)=2*(T*T) := by ac_rfl
    rw [k]
    omega
  have rp : remainder T X 1 h=0 := by simp [remainder,h]
  have rq : remainder E (D*D+X*X) (2*T) h=h*h := by
    unfold remainder E h
    have z := square_remainder X T
    unfold remainder at z
    omega
  have qd : D*D+X*X-E=h*(X+T) := by
    unfold E h
    have z := square_difference X T
    omega
  have z := quotient_remainder T X E (D*D+X*X) 1 (2*T) h
  rw [Int.one_mul,g,rp,rq,qd] at z
  change X*(E*E)-T*(D*D+X*X)*E-G*h*(D*D+X*X)=
    -(T*E+G*(X+T))*(h*h)
  rw [z,Int.zero_mul,Int.zero_sub,Int.neg_mul,Int.add_mul]
  have i : T*(h*h)*E=(T*E)*(h*h) := by ac_rfl
  have j : G*h*(h*(X+T))=(G*(X+T))*(h*h) := by ac_rfl
  rw [i,j]
  omega

theorem example_remainder_budget (D X T : Int) (hD : 0≤D)
    (hX : -D≤X ∧ X≤D) (hT : -D≤T ∧ T≤D) :
    let Q := D*D+T*T
    let G := D*D-T*T
    (-(4*(D*D*D)) ≤ T*Q+G*(X+T) ∧ T*Q+G*(X+T) ≤ 4*(D*D*D)) := by
  dsimp only
  have sq : T*T≤D*D := by
    by_cases h : 0≤T
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hT.2 h)
        (Int.mul_le_mul_of_nonneg_right hT.2 hD)
    · have hn : 0≤ -T := by omega
      have e : -T≤D := by omega
      have b := Int.le_trans (Int.mul_le_mul_of_nonneg_left e hn)
        (Int.mul_le_mul_of_nonneg_right e hD)
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using b
  have tt : 0≤T*T := by
    by_cases h : 0≤T
    · exact Int.mul_nonneg h h
    · have n : 0≤ -T := by omega
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg n n
  have dd : 0≤D*D := Int.mul_nonneg hD hD
  let Q := D*D+T*T
  let G := D*D-T*T
  have q0 : 0≤Q := by dsimp [Q]; omega
  have g0 : 0≤G := by dsimp [G]; omega
  have qb : Q≤2*(D*D) := by dsimp [Q]; omega
  have gb : G≤D*D := by dsimp [G]; omega
  have a := Int.mul_le_mul_of_nonneg_right hT.1 q0
  have b := Int.mul_le_mul_of_nonneg_right hT.2 q0
  have qa := Int.mul_le_mul_of_nonneg_left (c:=D) qb hD
  have c := Int.mul_le_mul_of_nonneg_left (c:=G) (show -(2*D)≤X+T by omega) g0
  have d := Int.mul_le_mul_of_nonneg_left (c:=G) (show X+T≤2*D by omega) g0
  have h2 : 0≤2*D := Int.mul_nonneg (by decide) hD
  have ga := Int.mul_le_mul_of_nonneg_right gb h2
  have e₁ : D*(2*(D*D))=2*(D*D*D) := by ac_rfl
  have e₂ : D*D*(2*D)=2*(D*D*D) := by ac_rfl
  rw [Int.neg_mul] at a
  rw [Int.mul_neg] at c
  rw [e₁] at qa
  rw [e₂] at ga
  change -(4*(D*D*D))≤T*Q+G*(X+T) ∧ T*Q+G*(X+T)≤4*(D*D*D)
  omega

#print axioms example_remainder_budget
#print axioms quotient_remainder
#print axioms reciprocal_quadratic_local
end QuotientReceipts

namespace ExactQuadrature

def sq (z : Int) := z*z
theorem sq_nonneg (z : Int) : 0≤sq z := by
  unfold sq
  by_cases hz : 0≤z
  · exact Int.mul_nonneg hz hz
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem first_square (d x t : Int) :
    sq (d+t)*(sq d+sq x)-2*d*((sq d-sq t)*x+2*sq d*t) =
    sq ((d+t)*x-d*(d-t)) := by
  simp only [sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  try rw [show (2:Int)*2=4 from rfl]
  have a : d*(d*(d*(t*4)))=4*(d*(d*(d*t))) := by ac_rfl
  have b : d*(d*(d*(x*2)))=2*(d*(d*(d*x))) := by ac_rfl
  have c : d*(x*(t*(t*2)))=2*(d*(x*(t*t))) := by ac_rfl
  rw [a,b,c]
  omega

theorem second_square (d t : Int) :
    3*sq (sq d+sq t)-2*sq d*sq (d+t)=sq d*sq (d-2*t)+3*sq (sq t) := by
  simp only [sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have a : d*(d*(d*(d*3)))=3*(d*(d*(d*d))) := by ac_rfl
  have b : d*(d*(d*(d*2)))=2*(d*(d*(d*d))) := by ac_rfl
  have c : d*(d*(d*(t*2)))=2*(d*(d*(d*t))) := by ac_rfl
  have e : d*(d*(t*(t*3)))=3*(d*(d*(t*t))) := by ac_rfl
  have f : d*(d*(t*(t*2)))=2*(d*(d*(t*t))) := by ac_rfl
  have g : d*(d*(t*(t*(2*2))))=4*(d*(d*(t*t))) := by
    rw [show (2:Int)*2=4 from rfl]; ac_rfl
  rw [a,b,c,e,f,g]
  omega

abbrev Cell := Int × Int
def span : List Cell → Int
  | [] => 0
  | (h,_)::l => h+span l
def tags (G : Int → Int) (x : Int) : List Cell → Int
  | [] => 0
  | (h,t)::l => h*G (x+t)+tags G (x+h) l
def budget : List Cell → Int
  | [] => 0
  | (h,t)::l => sq t+sq (h-t)+budget l

theorem interval_estimate (F G : Int → Int) (K H x : Int) (cs : List Cell)
    (valid : ∀ c ∈ cs, 0≤c.2 ∧ c.2≤c.1)
    (receipt : ∀ a b : Int,
      -(H*sq (b-a))≤K*(F b-F a-G a*(b-a)) ∧ K*(F b-F a-G a*(b-a))≤H*sq (b-a)) :
    -(H*budget cs)≤K*(F (x+span cs)-F x-tags G x cs) ∧
    K*(F (x+span cs)-F x-tags G x cs)≤H*budget cs := by
  induction cs generalizing x with
  | nil =>
    simp only [span,tags,budget,Int.add_zero,Int.sub_self,Int.sub_zero,Int.mul_zero,Int.neg_zero]
    exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons c l ih =>
    obtain ⟨w,t⟩ := c
    have hv := valid (w,t) (by simp)
    have hlo := receipt (x+t) x
    have hhi := receipt (x+t) (x+w)
    have tail := ih (x+w) (fun c hc => valid c (by simp [hc]))
    rw [show x+w-(x+t)=w-t by omega] at hhi
    simp only [show x-(x+t)= -t by omega,sq,Int.neg_mul,Int.mul_neg,Int.neg_neg] at hlo
    simp only [span,tags,budget,←Int.add_assoc,Int.mul_add,Int.mul_sub] at *
    simp only [sq,Int.mul_neg] at hlo hhi ⊢
    have e₁ : G (x+t)*w = w*G (x+t) := Int.mul_comm _ _
    rw [e₁] at hhi
    constructor <;> omega


def test (F G : Int → Int) (K H a b : Int) : Prop :=
  -(H*sq (b-a))≤K*(F b-F a-G a*(b-a)) ∧ K*(F b-F a-G a*(b-a))≤H*sq (b-a)
def cellReceipts (F G : Int → Int) (K H x : Int) : List Cell → Prop
  | [] => True
  | (h,t)::l => test F G K H (x+t) x ∧ test F G K H (x+t) (x+h) ∧
                  cellReceipts F G K H (x+h) l
theorem scoped_interval_estimate (F G : Int → Int) (K H x : Int) (cs : List Cell)
    (receipt : cellReceipts F G K H x cs) :
    -(H*budget cs)≤K*(F (x+span cs)-F x-tags G x cs) ∧
    K*(F (x+span cs)-F x-tags G x cs)≤H*budget cs := by
  induction cs generalizing x with
  | nil =>
    simp only [span,tags,budget,Int.add_zero,Int.sub_self,Int.sub_zero,Int.mul_zero,Int.neg_zero]
    exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons c l ih =>
    obtain ⟨w,t⟩ := c
    obtain ⟨hlo,hhi,rest⟩ := receipt
    have tail := ih (x+w) rest
    unfold test at hlo hhi
    rw [show x+w-(x+t)=w-t by omega] at hhi
    simp only [show x-(x+t)= -t by omega,sq,Int.neg_mul,Int.mul_neg,Int.neg_neg] at hlo
    simp only [span,tags,budget,←Int.add_assoc,Int.mul_add,Int.mul_sub] at *
    simp only [sq,Int.mul_neg] at hlo hhi ⊢
    have e₁ : G (x+t)*w = w*G (x+t) := Int.mul_comm _ _
    rw [e₁] at hhi
    constructor <;> omega

theorem tag_budget_le (m : Int) (cs : List Cell)
    (valid : ∀ c ∈ cs, 0≤c.2 ∧ c.2≤c.1 ∧ c.1≤m) :
    budget cs≤m*span cs := by
  induction cs with
  | nil => simp [span,budget]
  | cons c l ih =>
    obtain ⟨w,t⟩ := c
    obtain ⟨ht,htw,hwm⟩ := valid (w,t) (by simp)
    have a := Int.mul_le_mul_of_nonneg_left (Int.le_trans htw hwm) ht
    have b := Int.mul_le_mul_of_nonneg_left (show w-t≤m by omega) (show 0≤w-t by omega)
    have z := ih (fun c hc => valid c (by simp [hc]))
    simp only [span,budget,sq,Int.mul_add,Int.sub_mul] at *
    have e : t*m=m*t := Int.mul_comm _ _
    have f : w*m=m*w := Int.mul_comm _ _
    rw [e] at a
    rw [e,f] at b
    omega


theorem improved_upper (d x t : Int) :
    4*(sq d*d)*((sq d-sq t)*x+2*sq d*t) ≤ 3*(sq d+sq x)*sq (sq d+sq t) := by
  let a := sq d+sq x
  let b := sq (sq d+sq t)
  let n := (sq d-sq t)*x+2*sq d*t
  have da := sq_nonneg d
  have aa : 0≤a := Int.add_nonneg da (sq_nonneg x)
  have a₁ : 2*d*n≤sq (d+t)*a := by
    have eq := first_square d x t
    have nn := sq_nonneg ((d+t)*x-d*(d-t))
    change sq (d+t)*a-2*d*n=sq ((d+t)*x-d*(d-t)) at eq
    omega
  have a₂ : 2*sq d*sq (d+t)≤3*b := by
    have eq := second_square d t
    have nn := Int.add_nonneg (Int.mul_nonneg da (sq_nonneg (d-2*t)))
      (Int.mul_nonneg (show (0:Int)≤3 by decide) (sq_nonneg (sq t)))
    change 3*b-2*sq d*sq (d+t)=sq d*sq (d-2*t)+3*sq (sq t) at eq
    omega
  have m₁ := Int.mul_le_mul_of_nonneg_left a₁
    (Int.mul_nonneg (show (0:Int)≤2 by decide) da)
  have m₂ := Int.mul_le_mul_of_nonneg_right a₂ aa
  change 4*(sq d*d)*n≤3*a*b
  have z₁ : 4*(sq d*d)*n = (2*sq d)*(2*d*n) := by
    rw [show (4:Int)=2*2 from rfl]; ac_rfl
  have z₂ : (2*sq d)*(sq (d+t)*a)=2*sq d*sq (d+t)*a := by ac_rfl
  have z₃ : 3*b*a=3*a*b := by ac_rfl
  rw [z₂] at m₁
  rw [z₁,←z₃]
  exact Int.le_trans m₁ m₂

theorem improved_two_sided (d x t : Int) :
    let num := 4*(sq d*d)*((sq d-sq t)*x+2*sq d*t)
    let den := 3*(sq d+sq x)*sq (sq d+sq t)
    (-den ≤ num ∧ num ≤ den) := by
  dsimp only
  refine ⟨?_,improved_upper d x t⟩
  have opp := improved_upper d (-x) (-t)
  have ne (z : Int) : sq (-z)=sq z := by simp only [sq,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  rw [ne x,ne t,Int.mul_neg,Int.mul_neg,←Int.neg_add,Int.mul_neg] at opp
  omega


theorem quotient_cleared_budget (d x t W U V S : Int) (dp : 0<d) (Wp : 0≤W)
    (hx : (sq d+sq x)*U=sq d*W*x)
    (ht : (sq d+sq t)*V=sq d*W*t)
    (hs : sq (sq d+sq t)*S=sq d*W*(sq d-sq t)) :
    -(3*W*sq (x-t))≤4*d*(U-V-S*(x-t)) ∧
    4*d*(U-V-S*(x-t))≤3*W*sq (x-t) := by
  let a := sq d+sq x
  let b := sq d+sq t
  let g := sq d-sq t
  let n := g*x+2*sq d*t
  let P := a*(b*b)
  let h := x-t
  have dpos : 0<sq d := Int.mul_pos dp dp
  have ap : 0<a := by have z := sq_nonneg x; dsimp [a]; omega
  have bp : 0<b := by have z := sq_nonneg t; dsimp [b]; omega
  have Pp : 0<P := Int.mul_pos ap (Int.mul_pos bp bp)
  change a*U=sq d*W*x at hx
  change b*V=sq d*W*t at ht
  change (b*b)*S=sq d*W*g at hs
  have A : P*U=(sq d*W)*(x*(b*b)) := by
    unfold P
    rw [show a*(b*b)*U=(b*b)*(a*U) by ac_rfl,hx]
    ac_rfl
  have B : P*V=(sq d*W)*(t*a*b) := by
    unfold P
    rw [show a*(b*b)*V=a*b*(b*V) by ac_rfl,ht]
    ac_rfl
  have C : P*(S*h)=(sq d*W)*(g*h*a) := by
    unfold P
    rw [show a*(b*b)*(S*h)=(a*h)*((b*b)*S) by ac_rfl,hs]
    ac_rfl
  have ident := QuotientReceipts.reciprocal_quadratic_local d x t
  change x*(b*b)-t*a*b-g*h*a= -(t*b+g*(x+t))*(h*h) at ident
  have lin : t*b+g*(x+t)=n := by
    dsimp only [b,g,n,sq]
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    have e : d*(d*(t*2))=2*(d*(d*t)) := by ac_rfl
    rw [e]
    omega
  rw [lin] at ident
  have F : P*(U-V-S*h) = -(sq d*W*(n*(h*h))) := by
    rw [Int.mul_sub,Int.mul_sub,A,B,C,←Int.mul_sub,←Int.mul_sub,ident]
    rw [Int.neg_mul,Int.mul_neg]
  have bound := improved_two_sided d x t
  change -(3*a*(b*b))≤4*(sq d*d)*n ∧ 4*(sq d*d)*n≤3*a*(b*b) at bound
  have mu := Int.mul_le_mul_of_nonneg_right bound.2 (Int.mul_nonneg Wp (sq_nonneg h))
  have ml := Int.mul_le_mul_of_nonneg_right bound.1 (Int.mul_nonneg Wp (sq_nonneg h))
  have rearrange : (4*(sq d*d)*n)*(W*(h*h)) = (4*d)*(sq d*W*(n*(h*h))) := by ac_rfl
  have cap : (3*a*(b*b))*(W*(h*h)) = P*(3*W*(h*h)) := by unfold P; ac_rfl
  change _ * (W*(h*h))≤_ * (W*(h*h)) at mu
  change _ * (W*(h*h))≤_ * (W*(h*h)) at ml
  rw [rearrange,cap] at mu
  rw [Int.neg_mul,rearrange,cap] at ml
  have E : P*((4*d)*(U-V-S*h)) = -((4*d)*(sq d*W*(n*(h*h)))) := by
    rw [show P*((4*d)*(U-V-S*h))=(4*d)*(P*(U-V-S*h)) by ac_rfl,F,Int.mul_neg]
  change -(3*W*(h*h))≤(4*d)*(U-V-S*h) ∧
    (4*d)*(U-V-S*h)≤3*W*(h*h)
  constructor
  · by_cases q : -(3*W*(h*h))≤(4*d)*(U-V-S*h)
    · exact q
    · have l := Int.mul_lt_mul_of_pos_left (show (4*d)*(U-V-S*h)< -(3*W*(h*h)) by omega) Pp
      rw [E,Int.mul_neg] at l
      omega
  · by_cases q : (4*d)*(U-V-S*h)≤3*W*(h*h)
    · exact q
    · have l := Int.mul_lt_mul_of_pos_left (show 3*W*(h*h)<(4*d)*(U-V-S*h) by omega) Pp
      rw [E] at l
      omega


theorem endpoint_span_nonneg (cs : List Cell)
    (valid : ∀ c ∈ cs, 0≤c.2 ∧ c.2≤c.1) : 0≤span cs := by
  induction cs with
  | nil => decide
  | cons c l ih =>
    obtain ⟨w,t⟩ := c
    have hv := valid (w,t) (List.Mem.head l)
    have tail := ih (fun q hq => valid q (List.Mem.tail _ hq))
    change 0≤w+span l
    change 0≤t ∧ t≤w at hv
    omega

theorem quotient_cell_receipts (d W : Int) (F G : Int → Int) (x : Int) (cs : List Cell)
    (dp : 0<d) (Wp : 0≤W)
    (valid : ∀ c ∈ cs, 0≤c.2 ∧ c.2≤c.1)
    (vals : ∀ y, x≤y → y≤x+span cs → (sq d+sq y)*F y=sq d*W*y)
    (slopes : ∀ y, x≤y → y≤x+span cs → sq (sq d+sq y)*G y=sq d*W*(sq d-sq y)) :
    cellReceipts F G (4*d) (3*W) x cs := by
  induction cs generalizing x with
  | nil => exact True.intro
  | cons c l ih =>
    obtain ⟨w,t⟩ := c
    obtain ⟨tpos,tw⟩ := valid (w,t) (List.Mem.head l)
    change 0≤t at tpos
    change t≤w at tw
    have hvalid : ∀ c ∈ l, 0≤c.2 ∧ c.2≤c.1 := fun q hq => valid q (List.Mem.tail _ hq)
    have tail := endpoint_span_nonneg l hvalid
    simp only [span] at vals slopes
    change test F G (4*d) (3*W) (x+t) x ∧ test F G (4*d) (3*W) (x+t) (x+w) ∧
      cellReceipts F G (4*d) (3*W) (x+w) l
    have ft := vals (x+t) (by omega) (by omega)
    have gt := slopes (x+t) (by omega) (by omega)
    refine ⟨?_,?_,ih (x+w) hvalid ?_ ?_⟩
    · exact quotient_cleared_budget d x (x+t) W (F x) (F (x+t)) (G (x+t)) dp Wp
        (vals x (by omega) (by omega)) ft gt
    · exact quotient_cleared_budget d (x+w) (x+t) W (F (x+w)) (F (x+t)) (G (x+t)) dp Wp
        (vals (x+w) (by omega) (by omega)) ft gt
    · intro y hy hz
      exact vals y (by omega) (by omega)
    · intro y hy hz
      exact slopes y (by omega) (by omega)

theorem quotient_tagged_budget (d W m : Int) (F G : Int → Int) (x : Int) (cs : List Cell)
    (dp : 0<d) (Wp : 0≤W)
    (valid : ∀ c ∈ cs, 0≤c.2 ∧ c.2≤c.1 ∧ c.1≤m)
    (vals : ∀ y, x≤y → y≤x+span cs → (sq d+sq y)*F y=sq d*W*y)
    (slopes : ∀ y, x≤y → y≤x+span cs → sq (sq d+sq y)*G y=sq d*W*(sq d-sq y)) :
    -(3*W*(m*span cs)) ≤ (4*d)*(F (x+span cs)-F x-tags G x cs) ∧
    (4*d)*(F (x+span cs)-F x-tags G x cs) ≤ 3*W*(m*span cs) := by
  have v : ∀ c ∈ cs, 0≤c.2 ∧ c.2≤c.1 := fun c hc => ⟨(valid c hc).1,(valid c hc).2.1⟩
  have b := tag_budget_le m cs valid
  have p := Int.mul_le_mul_of_nonneg_left b (Int.mul_nonneg (show (0:Int)≤3 by decide) Wp)
  have rec := quotient_cell_receipts d W F G x cs dp Wp v vals slopes
  obtain ⟨l,u⟩ := scoped_interval_estimate F G (4*d) (3*W) x cs rec
  exact ⟨Int.le_trans (Int.neg_le_neg p) l,Int.le_trans u p⟩


theorem integral_one_receipt (d W m : Int) (F G : Int → Int) (cs : List Cell)
    (dp : 0<d) (Wp : 0<W) (extent : span cs=2*d)
    (valid : ∀ c ∈ cs, 0≤c.2 ∧ c.2≤c.1 ∧ c.1≤m)
    (vals : ∀ y, -d≤y → y≤d → (sq d+sq y)*F y=sq d*W*y)
    (slopes : ∀ y, -d≤y → y≤d → sq (sq d+sq y)*G y=sq d*W*(sq d-sq y)) :
    -(6*W*m)≤4*(W*d-tags G (-d) cs) ∧ 4*(W*d-tags G (-d) cs)≤6*W*m := by
  have e : -d+span cs=d := by rw [extent]; omega
  have hp := vals d (by omega) (by omega)
  have hm := vals (-d) (by omega) (by omega)
  have neg : sq (-d)=sq d := by simp only [sq,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  rw [neg,Int.mul_neg] at hm
  have pos : 0<sq d+sq d := by have n : 0<sq d := Int.mul_pos dp dp; omega
  have endpoint : F d-F (-d)=W*d := by
    have eq : (sq d+sq d)*(F d-F (-d))=(sq d+sq d)*(W*d) := by
      rw [Int.mul_sub,hp,hm,Int.add_mul,←Int.mul_assoc]
      omega
    by_cases h : F d-F (-d) < W*d
    · have lt := Int.mul_lt_mul_of_pos_left h pos; omega
    · by_cases h' : W*d < F d-F (-d)
      · have lt := Int.mul_lt_mul_of_pos_left h' pos; omega
      · omega
  have r := quotient_tagged_budget d W m F G (-d) cs dp (by omega) valid
    (fun y a b => vals y a (by rwa [e] at b))
    (fun y a b => slopes y a (by rwa [e] at b))
  rw [e,endpoint,extent] at r
  have v₁ : 3*W*(m*(2*d))=d*(6*W*m) := by
    rw [show (6:Int)=3*2 by decide]; ac_rfl
  have v₂ : 4*d*(W*d-tags G (-d) cs)=d*(4*(W*d-tags G (-d) cs)) := by ac_rfl
  rw [v₁,v₂,←Int.mul_neg] at r
  constructor
  · by_cases h : -(6*W*m)≤4*(W*d-tags G (-d) cs)
    · exact h
    · have lt := Int.mul_lt_mul_of_pos_left (show 4*(W*d-tags G (-d) cs)< -(6*W*m) by omega) dp
      omega
  · by_cases h : 4*(W*d-tags G (-d) cs)≤6*W*m
    · exact h
    · have lt := Int.mul_lt_mul_of_pos_left (show 6*W*m<4*(W*d-tags G (-d) cs) by omega) dp
      omega


def commonScale (d : Int) (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => sq (sq d+sq x)*commonScale d (x+1) n

theorem commonScale_pos (d x : Int) (n : Nat) (dp : 0<d) : 0<commonScale d x n := by
  induction n generalizing x with
  | zero => change (0:Int)<1; decide
  | succ n ih =>
    have d2 : 0<sq d := Int.mul_pos dp dp
    have xx := sq_nonneg x
    have q : 0<sq d+sq x := by omega
    exact Int.mul_pos (Int.mul_pos q q) (ih (x+1))

theorem commonScale_dvd (d x : Int) (n : Nat) (y : Int)
    (lo : x≤y) (hi : y<x+(n:Int)) : sq (sq d+sq y)∣commonScale d x n := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases he : y=x
    · rw [he]
      exact Int.dvd_mul_right _ _
    · have q := ih (x+1) (by omega) (by omega)
      exact Int.dvd_trans q (Int.dvd_mul_left _ _)

def weight (d : Int) : Int := commonScale d (-d) (2*d+1).toNat
def scaledValue (d y : Int) : Int := (sq d*y)*(weight d/(sq d+sq y))
def scaledSlope (d y : Int) : Int :=
  (sq d*(sq d-sq y))*(weight d/sq (sq d+sq y))

theorem canonical_receipts (d m : Int) (dp : 0<d) (cs : List Cell)
    (extent : span cs=2*d) (valid : ∀ c ∈ cs, 0≤c.2 ∧ c.2≤c.1 ∧ c.1≤m) :
    -(6*weight d*m)≤4*(weight d*d-tags (scaledSlope d) (-d) cs) ∧
    4*(weight d*d-tags (scaledSlope d) (-d) cs)≤6*weight d*m := by
  refine integral_one_receipt d (weight d) m (scaledValue d) (scaledSlope d) cs dp
    (commonScale_pos d (-d) (2*d+1).toNat dp) extent valid ?_ ?_
  · intro y lo hi
    have e := Int.toNat_of_nonneg (show 0≤2*d+1 by omega)
    have h := commonScale_dvd d (-d) (2*d+1).toNat y lo (by omega)
    have hd : (sq d+sq y)∣weight d := by
      apply Int.dvd_trans (Int.dvd_mul_right _ _)
      exact h
    have cancel := Int.ediv_mul_cancel hd
    unfold scaledValue
    rw [show (sq d+sq y)*(sq d*y*(weight d/(sq d+sq y)))=
      (sq d*y)*(weight d/(sq d+sq y)*(sq d+sq y)) by ac_rfl,cancel]
    ac_rfl
  · intro y lo hi
    have e := Int.toNat_of_nonneg (show 0≤2*d+1 by omega)
    have h := commonScale_dvd d (-d) (2*d+1).toNat y lo (by omega)
    have hd : sq (sq d+sq y)∣weight d := h
    have cancel := Int.ediv_mul_cancel hd
    unfold scaledSlope
    rw [show sq (sq d+sq y)*(sq d*(sq d-sq y)*(weight d/sq (sq d+sq y)))=
      (sq d*(sq d-sq y))*(weight d/sq (sq d+sq y)*sq (sq d+sq y)) by ac_rfl,cancel]
    ac_rfl

#print axioms canonical_receipts
#print axioms scoped_interval_estimate
#print axioms quotient_cell_receipts
#print axioms integral_one_receipt
#print axioms quotient_tagged_budget
#print axioms quotient_cleared_budget
#print axioms improved_two_sided
#print axioms first_square
#print axioms second_square
#print axioms interval_estimate
#print axioms tag_budget_le
end ExactQuadrature

