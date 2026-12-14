import MeshNames
set_option autoImplicit false
namespace RationalMesh
open MeshNames TaggedAgreement

def prefixDen (f : Nat → Fraction) : Nat → Nat
  | 0 => (f 0).den
  | n+1 => prefixDen f n * (f (n+1)).den

theorem prefixDen_pos (f : Nat → Fraction) (n : Nat) : 0<prefixDen f n := by
  induction n with
  | zero => exact (f 0).positive
  | succ n ih => exact Nat.mul_pos ih (f (n+1)).positive

theorem prefixDen_dvd (f : Nat → Fraction) (x n : Nat) (hx : x≤n) :
    (f x).den∣prefixDen f n := by
  induction n with
  | zero =>
    have e : x=0 := Nat.eq_zero_of_le_zero hx
    subst x
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases e : x=n+1
    · subst x
      exact Nat.dvd_mul_left _ _
    · have hn : x≤n := by omega
      exact Nat.dvd_trans (ih hn) (Nat.dvd_mul_right _ _)

def liftHeight (D : Nat) (a : Fraction) : Int :=
  a.num * Int.ofNat (D / a.den)

theorem lift_exact (D : Nat) (a : Fraction) (h : a.den∣D) :
    liftHeight D a * Int.ofNat a.den = a.num*Int.ofNat D := by
  obtain ⟨k,hk⟩ := h
  unfold liftHeight
  rw [hk,Nat.mul_div_cancel_left k a.positive,Int.mul_assoc,
     show Int.ofNat (a.den*k)=Int.ofNat a.den*Int.ofNat k from Int.natCast_mul _ _,
     Int.mul_comm (Int.ofNat k) (Int.ofNat a.den)]

theorem lift_change (A B k : Nat) (a b : Fraction)
    (hA : a.den∣A) (hB : b.den∣B) (_hs : 0<A) (hk : B=A*k)
    (eq : a.num*Int.ofNat b.den=b.num*Int.ofNat a.den) :
    liftHeight B b=Int.ofNat k*liftHeight A a := by
  have ea := lift_exact A a hA
  have eb := lift_exact B b hB
  have pf : 0 < Int.ofNat a.den * Int.ofNat b.den :=
    Int.mul_pos (Int.ofNat_pos.mpr a.positive) (Int.ofNat_pos.mpr b.positive)
  have equal : (Int.ofNat a.den * Int.ofNat b.den)*liftHeight B b =
      (Int.ofNat a.den*Int.ofNat b.den)*(Int.ofNat k*liftHeight A a) := by
    calc
      _ = (liftHeight B b * Int.ofNat b.den)*Int.ofNat a.den := by ac_rfl
      _ = (b.num*Int.ofNat B)*Int.ofNat a.den := by rw [eb]
      _ = (b.num*Int.ofNat a.den)*Int.ofNat B := by ac_rfl
      _ = (a.num*Int.ofNat b.den)*(Int.ofNat A*Int.ofNat k) := by
        rw [←eq,hk,show Int.ofNat (A*k)=Int.ofNat A*Int.ofNat k from Int.natCast_mul _ _]
      _ = (a.num*Int.ofNat A)*(Int.ofNat b.den*Int.ofNat k) := by ac_rfl
      _ = (liftHeight A a*Int.ofNat a.den)*(Int.ofNat b.den*Int.ofNat k) := by rw [ea]
      _ = _ := by ac_rfl
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pf) equal

def grid (f : Nat → Fraction) (n : Nat) (x : Nat) : Int :=
  liftHeight (prefixDen f n) (f (min x n))

def gridSum (f : Nat → Fraction) (n : Nat) (pos : 0<n) (cs : List Cell) : Fraction :=
  ⟨tagged (grid f n) 0 cs, n*prefixDen f n, Nat.mul_pos pos (prefixDen_pos f n)⟩

theorem grid_readback (f : Nat → Fraction) (n x : Nat) (hx : x≤n) :
    grid f n x * Int.ofNat (f x).den=(f x).num*Int.ofNat (prefixDen f n) := by
  unfold grid
  rw [Nat.min_eq_left hx]
  exact lift_exact _ _ (prefixDen_dvd f x n hx)

#print axioms prefixDen_dvd
#print axioms lift_exact
#print axioms lift_change
#print axioms grid_readback
end RationalMesh

namespace RationalMesh
open MeshNames TaggedAgreement

structure Input where
  value : Nat → Nat → Fraction
  rate : Nat
  coherent : ∀ d e x y, 0<d → 0<e → x≤d → y≤e → x*e=y*d →
     (value d x).num*Int.ofNat (value e y).den =
       (value e y).num*Int.ofNat (value d x).den
  lipschitz : ∀ d x y cap, 0<d → x≤d → y≤d → x≤y+cap → y≤x+cap →
    let a := value d x;
    let b := value d y;
    let z := Int.ofNat d*(a.num*Int.ofNat b.den-b.num*Int.ofNat a.den);
    let e := Int.ofNat (rate*cap)*(Int.ofNat a.den*Int.ofNat b.den);
    -e≤z ∧ z≤e

def height (I : Input) (D U x : Nat) : Int :=
  Int.ofNat D * liftHeight U (I.value D (min x D))

theorem min_close (x y D cap : Nat) (h : x≤y+cap) : min x D≤min y D+cap := by
  omega

theorem height_local (I : Input) (D U cap : Nat) (hD : 0<D)
    (hU : prefixDen (I.value D) D∣U) :
    localBound (height I D U) cap (Int.ofNat (I.rate*cap*U)) := by
  intro x y hx hy
  let a := I.value D (min x D)
  let b := I.value D (min y D)
  let p := Int.ofNat a.den * Int.ofNat b.den
  have ppos : 0<p := Int.mul_pos (Int.ofNat_pos.mpr a.positive) (Int.ofNat_pos.mpr b.positive)
  have ea := lift_exact U a (Nat.dvd_trans (prefixDen_dvd _ _ _ (Nat.min_le_right _ _)) hU)
  have eb := lift_exact U b (Nat.dvd_trans (prefixDen_dvd _ _ _ (Nat.min_le_right _ _)) hU)
  have bd := I.lipschitz D (min x D) (min y D) cap hD
    (Nat.min_le_right _ _) (Nat.min_le_right _ _) (min_close x y D cap hx) (min_close y x D cap hy)
  change -(Int.ofNat (I.rate*cap)*p)≤
      Int.ofNat D*(a.num*Int.ofNat b.den-b.num*Int.ofNat a.den) ∧
      Int.ofNat D*(a.num*Int.ofNat b.den-b.num*Int.ofNat a.den)≤
      Int.ofNat (I.rate*cap)*p at bd
  have eqv : p*(height I D U x-height I D U y) =
      Int.ofNat U*(Int.ofNat D*(a.num*Int.ofNat b.den-b.num*Int.ofNat a.den)) := by
    change p*(Int.ofNat D*liftHeight U a-Int.ofNat D*liftHeight U b)=_
    unfold p
    rw [Int.mul_sub,Int.mul_sub,Int.mul_sub]
    have l : (Int.ofNat a.den*Int.ofNat b.den)*(Int.ofNat D*liftHeight U a) =
        Int.ofNat U*(Int.ofNat D*(a.num*Int.ofNat b.den)) := by
      calc
        _ = (liftHeight U a*Int.ofNat a.den)*(Int.ofNat b.den*Int.ofNat D) := by ac_rfl
        _ = _ := by rw [ea]; ac_rfl
    have r : (Int.ofNat a.den*Int.ofNat b.den)*(Int.ofNat D*liftHeight U b) =
        Int.ofNat U*(Int.ofNat D*(b.num*Int.ofNat a.den)) := by
      calc
        _ = (liftHeight U b*Int.ofNat b.den)*(Int.ofNat a.den*Int.ofNat D) := by ac_rfl
        _ = _ := by rw [eb]; ac_rfl
    rw [l,r]
  have lo := Int.mul_le_mul_of_nonneg_left (c := Int.ofNat U) bd.1 (Int.ofNat_zero_le U)
  have hi := Int.mul_le_mul_of_nonneg_left (c := Int.ofNat U) bd.2 (Int.ofNat_zero_le U)
  rw [←eqv,Int.mul_neg] at lo
  rw [←eqv] at hi
  have c : Int.ofNat U*(Int.ofNat (I.rate*cap)*p) = p*Int.ofNat (I.rate*cap*U) := by
    rw [show Int.ofNat (I.rate*cap*U)=Int.ofNat (I.rate*cap)*Int.ofNat U from Int.natCast_mul _ _]
    ac_rfl
  rw [c,←Int.mul_neg] at lo
  rw [c] at hi
  exact ⟨Int.le_of_mul_le_mul_left lo ppos,Int.le_of_mul_le_mul_left hi ppos⟩

theorem scale_min (k x d : Nat) : min (k*x) (k*d)=k*min x d := by
  cases Nat.le_total x d with
  | inl h => rw [Nat.min_eq_left h,Nat.min_eq_left (Nat.mul_le_mul_left _ h)]
  | inr h => rw [Nat.min_eq_right h,Nat.min_eq_right (Nat.mul_le_mul_left _ h)]

theorem height_transport (I : Input) (d k U s : Nat) (hd : 0<d) (hk : 0<k)
    (hU : prefixDen (I.value (k*d)) (k*d)∣U) (eq : U=prefixDen (I.value d) d*s) (x : Nat) :
    height I (k*d) U (k*x) =
      (Int.ofNat (k*d)*Int.ofNat s)*grid (I.value d) d x := by
  let u := min x d
  let A := prefixDen (I.value d) d
  have ub : u≤d := Nat.min_le_right _ _
  have cb : k*u≤k*d := Nat.mul_le_mul_left _ ub
  have co := I.coherent d (k*d) u (k*u) hd (Nat.mul_pos hk hd) ub cb (by ac_rfl)
  have lv := lift_change A U s (I.value d u) (I.value (k*d) (k*u))
    (prefixDen_dvd _ _ _ ub) (Nat.dvd_trans (prefixDen_dvd _ _ _ cb) hU)
    (prefixDen_pos _ _) eq co
  unfold height grid
  rw [scale_min]
  change Int.ofNat (k*d)*liftHeight U (I.value (k*d) (k*u)) =
    (Int.ofNat (k*d)*Int.ofNat s)*liftHeight A (I.value d u)
  rw [lv,Int.mul_assoc]

#print axioms height_local
#print axioms height_transport
end RationalMesh

namespace RationalMesh
open MeshNames TaggedAgreement
theorem half_budgets (L k d e P Q : Nat)
    (hp : 2*L*k*P≤d) (hq : 2*L*k*Q≤e) :
    (k*L)*(e*P+d*Q)≤e*d := by
  have a : 2*((k*L)*(e*P))≤e*d := by
    rw [show 2*((k*L)*(e*P))=e*(2*L*k*P) by ac_rfl]
    exact Nat.mul_le_mul_left e hp
  have b : 2*((k*L)*(d*Q))≤e*d := by
    rw [show 2*((k*L)*(d*Q))=d*(2*L*k*Q) by ac_rfl,Nat.mul_comm e d]
    exact Nat.mul_le_mul_left d hq
  rw [Nat.mul_add]
  omega

theorem ofMul (a b : Nat) : Int.ofNat (a*b)=Int.ofNat a*Int.ofNat b := Int.natCast_mul _ _

theorem rational_agreement (I : Input) (d e k P Q : Nat) (hd : 0<d) (he : 0<e)
    (p q : List Cell) (hp : valid P p) (hq : valid Q q)
    (dp : span p=d) (eq : span q=e)
    (cp : 2*I.rate*k*P≤d) (cq : 2*I.rate*k*Q≤e) :
    close k (gridSum (I.value d) d hd p) (gridSum (I.value e) e he q) := by
  let D := e*d
  let A := prefixDen (I.value d) d
  let B := prefixDen (I.value e) e
  let C := prefixDen (I.value D) D
  let U := A*(B*C)
  have Dpos : 0<D := Nat.mul_pos he hd
  have CU : C∣U := ⟨A*B,by dsimp [U]; ac_rfl⟩
  have eqD : d*e=D := Nat.mul_comm _ _
  have left : ∀ x, height I D U (e*x)=
       (Int.ofNat D*Int.ofNat (B*C))*grid (I.value d) d x :=
    height_transport I d e U (B*C) hd he CU rfl
  have right : ∀ x, height I D U (d*x)=
       (Int.ofNat D*Int.ofNat (A*C))*grid (I.value e) e x := by
    have hU : prefixDen (I.value (d*e)) (d*e)∣U := by rw [eqD]; exact CU
    have z := height_transport I e d U (A*C) he hd hU (by dsimp [U,B]; ac_rfl)
    rw [eqD] at z
    exact z
  have sa : span (scale e p)=span (scale d q) := by rw [scale_span,scale_span,dp,eq,eqD]
  have sp : span (scale e p)=D := by rw [scale_span,dp]
  have mpos : 0<Int.ofNat (D*C) := Int.ofNat_pos.mpr (Nat.mul_pos Dpos (prefixDen_pos _ _))
  have lp : tagged (height I D U) 0 (scale e p) =
      Int.ofNat (D*C) * ((gridSum (I.value d) d hd p).num*Int.ofNat (gridSum (I.value e) e he q).den) := by
    have z := tagged_scale (grid (I.value d) d) (height I D U) e (Int.ofNat D*Int.ofNat (B*C)) left p 0
    rw [Nat.mul_zero] at z
    rw [z]
    change Int.ofNat e*(Int.ofNat D*Int.ofNat (B*C))*tagged (grid (I.value d) d) 0 p =
     Int.ofNat (D*C)*(tagged (grid (I.value d) d) 0 p * Int.ofNat (e*B))
    simp only [ofMul]
    ac_rfl
  have rq : tagged (height I D U) 0 (scale d q) =
      Int.ofNat (D*C) * ((gridSum (I.value e) e he q).num*Int.ofNat (gridSum (I.value d) d hd p).den) := by
    have z := tagged_scale (grid (I.value e) e) (height I D U) d (Int.ofNat D*Int.ofNat (A*C)) right q 0
    rw [Nat.mul_zero] at z
    rw [z]
    change Int.ofNat d*(Int.ofNat D*Int.ofNat (A*C))*tagged (grid (I.value e) e) 0 q =
     Int.ofNat (D*C)*(tagged (grid (I.value e) e) 0 q * Int.ofNat (d*A))
    simp only [ofMul]
    ac_rfl
  have budget : Int.ofNat k*(Int.ofNat (span (scale e p))*
        (Int.ofNat (I.rate*(e*P)*U)+Int.ofNat (I.rate*(d*Q)*U))) ≤
      Int.ofNat (D*C)*(Int.ofNat (gridSum (I.value d) d hd p).den*
        Int.ofNat (gridSum (I.value e) e he q).den) := by
    rw [sp]
    have hb := Nat.mul_le_mul_left (D*U) (half_budgets I.rate k d e P Q cp cq)
    have li : Int.ofNat k*(Int.ofNat D*
       (Int.ofNat (I.rate*(e*P)*U)+Int.ofNat (I.rate*(d*Q)*U))) =
       Int.ofNat ((D*U)*((k*I.rate)*(e*P+d*Q))) := by
      rw [Nat.mul_add (k*I.rate),Nat.mul_add (D*U)]
      simp only [ofMul,Int.mul_add]
      congr 1 <;> ac_rfl
    have ri : Int.ofNat (D*C)*(Int.ofNat (gridSum (I.value d) d hd p).den*
        Int.ofNat (gridSum (I.value e) e he q).den)=Int.ofNat ((D*U)*D) := by
      dsimp only [gridSum]
      change Int.ofNat (D*C)*(Int.ofNat (d*A)*Int.ofNat (e*B))=_
      simp only [D,U,ofMul]
      ac_rfl
    rw [li,ri]
    exact Int.ofNat_le.mpr hb
  exact read_shared_bound (scale e p) (scale d q) (height I D U) 0 (e*P) (d*Q) k
    _ _ _ mpos _ _ (scale_valid _ _ _ hp) (scale_valid _ _ _ hq) sa lp rq
    (height_local I D U _ Dpos CU) (height_local I D U _ Dpos CU) budget

def count (I : Input) (n : Nat) : Nat := 2*I.rate*n+1
def name (I : Input) (n : Nat) : Fraction :=
  gridSum (I.value (count I n)) (count I n) (Nat.zero_lt_succ _) (fineCells (count I n))

theorem input_name (I : Input) (k n m : Nat) (hn : k≤n) (hm : k≤m) :
    close k (name I n) (name I m) := by
  apply rational_agreement I _ _ k 1 1 _ _ _ _
    (fine_valid _) (fine_valid _) (fine_span _) (fine_span _)
  · unfold count
    rw [Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hn) (Nat.le_add_right _ _)
  · unfold count
    rw [Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hm) (Nat.le_add_right _ _)

theorem input_independent (I : Input) (k n d Q : Nat) (hd : 0<d) (hn : k≤n)
    (p : List Cell) (hp : valid Q p) (dp : span p=d) (fine : 2*I.rate*k*Q≤d) :
    close k (name I n) (gridSum (I.value d) d hd p) := by
  apply rational_agreement I _ _ k 1 Q _ _ _ _
    (fine_valid _) hp (fine_span _) dp
  · unfold count
    rw [Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hn) (Nat.le_add_right _ _)
  · exact fine

#print axioms input_independent
#print axioms rational_agreement
#print axioms input_name
end RationalMesh
