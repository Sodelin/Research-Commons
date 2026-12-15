import CofinalChartCompatibility
set_option autoImplicit false
namespace UnitPowerModulus
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
variable {x y : Value}

private theorem nonneg_mul {a b : Int} (ha : 0≤a) (hb : 0≤b) : 0≤a*b := by
  by_cases p : 0<a
  · have r := scale p hb
    rw [timesComm a 0,zeroTimes] at r
    exact r
  rw [anti (order p) ha,zeroTimes]
  exact refl _

private theorem nonneg_scale {a x y : Int} (ha : 0≤a) (p : x≤y) : a*x≤a*y := by
  by_cases h : 0<a
  · exact scale h p
  rw [anti (order h) ha,zeroTimes,zeroTimes]
  exact refl _

private theorem right_mono {a x y : Int} (ha : 0≤a) (p : x≤y) : x*a≤y*a := by
  rw [timesComm x a,timesComm y a]
  exact nonneg_scale ha p

private theorem nonneg_sub {a b : Int} (h : a≤b) : 0≤b-a := by
  have f := orderJoin h (refl (-a))
  rw [inverse] at f
  exact f

theorem ipow_pos {d : Int} (p : 0<d) (n : Nat) : 0<d^n := by
  induction n with
  | zero => exact positive 0
  | succ n r => rw [Int.pow_succ]; exact mulPos r p

private theorem ipow_nonneg {d : Int} (p : 0≤d) (n : Nat) : 0≤d^n := by
  induction n with
  | zero => exact weak (positive 0)
  | succ n r => rw [Int.pow_succ]; exact nonneg_mul r p

theorem ipow_mono {p q : Int} (a : 0≤p) (h : p≤q) (n : Nat) : p^n≤q^n := by
  induction n with
  | zero => exact refl _
  | succ n t =>
    rw [Int.pow_succ,Int.pow_succ]
    exact tri (right_mono a t) (nonneg_scale (ipow_nonneg (tri a h) n) h)

theorem ipow_prod (a b : Int) (n : Nat) : a^n*b^n=(a*b)^n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [Int.pow_succ a,Int.pow_succ b,Int.pow_succ (a*b),Spike.Stack.mix, h]

private theorem power_next (p q : Int) (n : Nat) :
    q^(n+1)-p^(n+1) = (q^n-p^n)*q+p^n*(q-p) := by
  rw [Int.pow_succ q,Int.pow_succ p,subTimes,timesSub]
  rw [comm (q^n*q-p^n*q)]
  exact (close _ _ _).symm

/-- The actual distance is amplified at least as its nth power.
    Exponent n+1 avoids all exceptional conventions at exponent zero. -/
theorem diff_lower (n : Nat) {p q : Int} (a : 0≤p) (h : p≤q) :
    (q-p)^(n+1) ≤ q^(n+1)-p^(n+1) := by
  have d := nonneg_sub h
  have e : q-p≤q := by
    have v := negOrder a
    rw [Int.neg_zero] at v
    have l := orderJoin (refl q) v
    rw [Int.add_zero] at l
    exact l
  induction n with
  | zero =>
    rw [Int.pow_succ,Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.pow_zero,Int.pow_zero,
      Int.one_mul,Int.one_mul,Int.one_mul]
    exact refl _
  | succ n ih =>
    rw [Int.pow_succ (q-p) (n+1),power_next p q (n+1)]
    have a1 := nonneg_scale (ipow_nonneg d (n+1)) e
    have a2 := right_mono (tri a h) ih
    have a3 := orderJoin (refl ((q^(n+1)-p^(n+1))*q)) (nonneg_mul (ipow_nonneg a (n+1)) d)
    rw [Int.add_zero] at a3
    exact tri (tri a1 a2) a3

theorem diff_upper (n : Nat) {p q D : Int} (a : 0≤p) (h : p≤q) (cap : q≤D) :
    q^(n+1)-p^(n+1) ≤ Int.ofNat (n+1)*(D^n*(q-p)) := by
  have d := nonneg_sub h
  have dD := tri (tri a h) cap
  induction n with
  | zero =>
    rw [Int.pow_succ q,Int.pow_succ p,Int.pow_zero q,Int.pow_zero p,Int.pow_zero D,
      Int.one_mul,Int.one_mul,Int.one_mul]
    change q-p≤1*(q-p)
    rw [Int.one_mul]
    exact refl _
  | succ n ih =>
    rw [power_next p q (n+1)]
    have F : 0≤q^(n+1)-p^(n+1) := nonneg_sub (ipow_mono a h (n+1))
    have a1 := tri (nonneg_scale F cap) (right_mono dD ih)
    have a2 := right_mono d (ipow_mono a (tri h cap) (n+1))
    have S := orderJoin a1 a2
    have E : Int.ofNat (n+1)*(D^n*(q-p))*D+D^(n+1)*(q-p) =
        Int.ofNat (n+1+1)*(D^(n+1)*(q-p)) := by
      rw [show Int.ofNat (n+1+1) = Int.ofNat (n+1)+1 from rfl,distributeLeft,Int.one_mul,
        Int.pow_succ D n]
      conv => lhs; simp only [slide,timesComm,switch]
      conv => rhs; simp only [slide,timesComm,switch]
    exact E ▸ S

def power (n : Nat) (x : Value) : Value := ⟨x.v^n,x.d^n,ipow_pos x.pos n⟩

private theorem coord_lo (h : le (atom 0) x) : 0≤x.v := by
  change 0*x.d≤x.v*1 at h
  rwa [zeroTimes,timesComm x.v 1,Int.one_mul] at h

private theorem coord_hi (h : le x (atom 1)) : x.v≤x.d := by
  change x.v*1≤1*x.d at h
  rwa [timesComm x.v 1,Int.one_mul,Int.one_mul] at h

theorem inverse_rank (n : Nat) {j : Int} (hj : 0<j) (hx : le (atom 0) x)
    (e : Sep j x y) : Sep (j^(n+1)) (power (n+1) x) (power (n+1) y) := by
  let D := x.d*y.d
  let P := x.v*y.d
  let Q := y.v*x.d
  let N := Q-P
  have sn : 0≤P := nonneg_mul (coord_lo hx) (weak y.pos)
  have q : P≤Q := weak (RelationalTail.pos hj e)
  have W := ipow_mono (weak (mulPos x.pos y.pos) : 0≤D) e (n+1)
  rw [←ipow_prod j N] at W
  have Z := tri W (scale (ipow_pos hj (n+1)) (diff_lower n sn q))
  change x.d^(n+1)*y.d^(n+1) ≤ j^(n+1)*(y.v^(n+1)*x.d^(n+1)-x.v^(n+1)*y.d^(n+1))
  rw [ipow_prod,ipow_prod,ipow_prod]
  exact Z

theorem forward_rank (n : Nat) {j : Int} (hj : 0<j) (hx : le (atom 0) x)
    (xy : lt x y) (_xb : le x (atom 1)) (yb : le y (atom 1)) :
    Sep j (power (n+1) x) (power (n+1) y) → Sep (Int.ofNat (n+1)*j) x y := by
  let D := x.d*y.d
  let P := x.v*y.d
  let Q := y.v*x.d
  let N := Q-P
  have sn : 0≤P := nonneg_mul (coord_lo hx) (weak y.pos)
  have q : P≤Q := weak xy
  have cap : Q≤D := by
    have p := rightScale x.pos (coord_hi yb)
    rwa [timesComm y.d x.d] at p
  intro h
  change x.d^(n+1)*y.d^(n+1) ≤ j*(y.v^(n+1)*x.d^(n+1)-x.v^(n+1)*y.d^(n+1)) at h
  rw [ipow_prod,ipow_prod,ipow_prod] at h
  have H : D^(n+1) ≤ j*(Q^(n+1)-P^(n+1)) := h
  have E := tri H (scale hj (diff_upper n sn q cap))
  change D≤(Int.ofNat (n+1)*j)*N
  apply unscale (ipow_pos (mulPos x.pos y.pos : 0<D) n)
  rw [←Int.pow_succ]
  have I : D^n*((Int.ofNat (n+1)*j)*N)=j*(Int.ofNat (n+1)*(D^n*N)) := by
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]
  exact I.symm ▸ E

theorem increasing (n : Nat) (hx : le (atom 0) x) (xy : lt x y) :
    lt (power (n+1) x) (power (n+1) y) := by
  have p : Sep (x.d*y.d) x y := by
    have E : (1:Int)≤y.v*x.d-x.v*y.d := (gap _ _).mp xy
    have p := scale (mulPos x.pos y.pos) E
    rwa [timesComm _ 1,Int.one_mul] at p
  exact RelationalTail.pos (ipow_pos (mulPos x.pos y.pos) (n+1))
    (inverse_rank n (mulPos x.pos y.pos) hx p)

theorem weakly (n : Nat) (hx : le (atom 0) x) (xy : le x y) :
    le (power (n+1) x) (power (n+1) y) := by
  change x.v^(n+1)*y.d^(n+1)≤y.v^(n+1)*x.d^(n+1)
  rw [ipow_prod,ipow_prod]
  exact ipow_mono (nonneg_mul (coord_lo hx) (weak y.pos)) xy _

def chart (n : Nat) : CofinalChart.Chart (power (n+1)) (atom 0) (atom 1) :=
  ⟨(by change (0:Int)≤1; decide),
    fun x y h p _=>weakly n h p,fun x y h p _=>increasing n h p,
    fun j hj=>⟨Int.ofNat (n+1)*j,mulPos (positive n) hj,fun x y h p r=>
      forward_rank n hj h p (transV (weak p) r) r⟩,
    fun j hj=>⟨j^(n+1),ipow_pos hj _,fun x y h _=>inverse_rank n hj h⟩⟩

theorem zero_pow (n : Nat) : (0:Int)^(n+1)=0 := by
  rw [Int.pow_succ,timesComm,zeroTimes]

theorem one_pow (n : Nat) : (1:Int)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,ih,Int.one_mul]

theorem rank_test (n : Nat) {j : Int} (hj : 0<j) (k : Int) :
    Sep k (power (n+1) (atom 0)) (power (n+1) (ZeroSquareInverseSharp.reciprocal j hj)) ↔ j^(n+1)≤k := by
  change 1^(n+1)*j^(n+1) ≤ k*(1^(n+1)*1^(n+1)-0^(n+1)*j^(n+1)) ↔ j^(n+1)≤k
  rw [one_pow,zero_pow,zeroTimes,Int.one_mul,Int.one_mul,
    Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm k 1,Int.one_mul]

theorem optimal (n : Nat) {j : Int} (hj : 0<j) (k : Int) :
    (∀ x y,le (atom 0) x → le y (atom 1) → Sep j x y → Sep k (power (n+1) x) (power (n+1) y)) ↔
      j^(n+1)≤k := by
  constructor
  · intro h
    have hi : le (ZeroSquareInverseSharp.reciprocal j hj) (atom 1) := by
      change (1:Int)*1≤1*j
      rw [Int.one_mul,Int.one_mul]
      exact hj
    exact (rank_test n hj k).mp (h _ _ (refl _) hi ((ZeroSquareInverseSharp.source_rank hj j).mpr (refl _)))
  · intro h x y p _ e
    have S := inverse_rank n hj p e
    exact tri S (rightScale ((gap _ _).mp (RelationalTail.pos (ipow_pos hj _) S)) h)

#print axioms diff_lower
#print axioms diff_upper
#print axioms inverse_rank
#print axioms forward_rank
#print axioms chart
#print axioms rank_test
#print axioms optimal
end UnitPowerModulus
