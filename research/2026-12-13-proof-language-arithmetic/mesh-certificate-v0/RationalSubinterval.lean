import RealAdd
set_option autoImplicit false
namespace RationalMesh
open MeshNames TaggedAgreement

def gridWindow (f : Nat → Fraction) (n x : Nat) (pos : 0<n) (cs : List Cell) : Fraction :=
  ⟨tagged (grid f n) x cs, n*prefixDen f n, Nat.mul_pos pos (prefixDen_pos f n)⟩

theorem subinterval_agreement (I : Input) (d e k P Q x y : Nat) (hd : 0<d) (he : 0<e)
    (p q : List Cell) (hp : valid P p) (hq : valid Q q)
    (align : e*x=d*y) (same : e*span p=d*span q) (inside : span p≤d)
    (cp : 2*I.rate*k*P≤d) (cq : 2*I.rate*k*Q≤e) :
    close k (gridWindow (I.value d) d x hd p) (gridWindow (I.value e) e y he q) := by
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
  have sa : span (scale e p)=span (scale d q) := by rw [scale_span,scale_span,same]
  have sp : span (scale e p)≤D := by rw [scale_span]; exact Nat.mul_le_mul_left e inside
  have mpos : 0<Int.ofNat (D*C) := Int.ofNat_pos.mpr (Nat.mul_pos Dpos (prefixDen_pos _ _))
  have lp : tagged (height I D U) (e*x) (scale e p) =
      Int.ofNat (D*C) * ((gridWindow (I.value d) d x hd p).num*Int.ofNat (gridWindow (I.value e) e y he q).den) := by
    have z := tagged_scale (grid (I.value d) d) (height I D U) e (Int.ofNat D*Int.ofNat (B*C)) left p x
    rw [z]
    change Int.ofNat e*(Int.ofNat D*Int.ofNat (B*C))*tagged (grid (I.value d) d) x p =
     Int.ofNat (D*C)*(tagged (grid (I.value d) d) x p * Int.ofNat (e*B))
    simp only [ofMul]
    ac_rfl
  have rq : tagged (height I D U) (e*x) (scale d q) =
      Int.ofNat (D*C) * ((gridWindow (I.value e) e y he q).num*Int.ofNat (gridWindow (I.value d) d x hd p).den) := by
    have z := tagged_scale (grid (I.value e) e) (height I D U) d (Int.ofNat D*Int.ofNat (A*C)) right q y
    rw [←align] at z
    rw [z]
    change Int.ofNat d*(Int.ofNat D*Int.ofNat (A*C))*tagged (grid (I.value e) e) y q =
     Int.ofNat (D*C)*(tagged (grid (I.value e) e) y q * Int.ofNat (d*A))
    simp only [ofMul]
    ac_rfl
  have budget : Int.ofNat k*(Int.ofNat (span (scale e p))*
        (Int.ofNat (I.rate*(e*P)*U)+Int.ofNat (I.rate*(d*Q)*U))) ≤
      Int.ofNat (D*C)*(Int.ofNat (gridWindow (I.value d) d x hd p).den*
        Int.ofNat (gridWindow (I.value e) e y he q).den) := by
    have B0 : 0≤Int.ofNat (I.rate*(e*P)*U)+Int.ofNat (I.rate*(d*Q)*U) :=
      Int.add_nonneg (Int.ofNat_zero_le _) (Int.ofNat_zero_le _)
    have s0 : Int.ofNat (span (scale e p))≤Int.ofNat D := Int.ofNat_le.mpr sp
    have s1 := Int.mul_le_mul_of_nonneg_left (c:=Int.ofNat k)
      (Int.mul_le_mul_of_nonneg_right s0 B0) (Int.ofNat_zero_le _)
    apply Int.le_trans s1
    have hb := Nat.mul_le_mul_left (D*U) (half_budgets I.rate k d e P Q cp cq)
    have li : Int.ofNat k*(Int.ofNat D*
       (Int.ofNat (I.rate*(e*P)*U)+Int.ofNat (I.rate*(d*Q)*U))) =
       Int.ofNat ((D*U)*((k*I.rate)*(e*P+d*Q))) := by
      rw [Nat.mul_add (k*I.rate),Nat.mul_add (D*U)]
      simp only [ofMul,Int.mul_add]
      congr 1 <;> ac_rfl
    have ri : Int.ofNat (D*C)*(Int.ofNat (gridWindow (I.value d) d x hd p).den*
        Int.ofNat (gridWindow (I.value e) e y he q).den)=Int.ofNat ((D*U)*D) := by
      dsimp only [gridWindow]
      change Int.ofNat (D*C)*(Int.ofNat (d*A)*Int.ofNat (e*B))=_
      simp only [D,U,ofMul]
      ac_rfl
    rw [li,ri]
    exact Int.ofNat_le.mpr hb
  exact read_shared_bound (scale e p) (scale d q) (height I D U) (e*x) (e*P) (d*Q) k
    _ _ _ mpos _ _ (scale_valid _ _ _ hp) (scale_valid _ _ _ hq) sa lp rq
    (height_local I D U _ Dpos CU) (height_local I D U _ Dpos CU) budget

#print axioms subinterval_agreement
end RationalMesh

namespace RationalMesh
open MeshNames TaggedAgreement RealNames

theorem tagged_append (f : Nat → Int) (off : Nat) (p q : List Cell) :
    tagged f off (p++q)=tagged f off p+tagged f (off+span p) q := by
  induction p generalizing off with
  | nil => simp [tagged,span]
  | cons a p ih =>
    simp only [List.cons_append,tagged,span,ih,Nat.add_assoc,Int.add_assoc]

theorem fine_append (a b : Nat) : fineCells (a+b)=fineCells a++fineCells b := by
  induction a with
  | zero => simp [fineCells]
  | succ a ih => rw [Nat.succ_add,fineCells,fineCells,List.cons_append,ih]

def subApprox (I : Input) (d u h n : Nat) (hd : 0<d) : Fraction :=
  let s := count I n
  gridWindow (I.value (d*s)) (d*s) (u*s) (Nat.mul_pos hd (Nat.zero_lt_succ _))
    (fineCells (h*s))

theorem size_budget (I : Input) (d k n : Nat) (hd : 0<d) (hn : k≤n) :
    2*I.rate*k*1≤d*count I n := by
  rw [Nat.mul_one]
  have a : 2*I.rate*k≤count I n := Nat.le_trans (Nat.mul_le_mul_left _ hn) (Nat.le_add_right _ _)
  have b : count I n≤d*count I n := by
    have e := Nat.mul_le_mul_right (count I n) hd
    simpa only [Nat.one_mul] using e
  exact Nat.le_trans a b

theorem subAgreement (I : Input) (d u h k n m : Nat) (hd : 0<d) (bound : h≤d)
    (hn : k≤n) (hm : k≤m) :
    close k (subApprox I d u h n hd) (subApprox I d u h m hd) := by
  unfold subApprox
  apply subinterval_agreement I _ _ k 1 1 _ _ _ _ _ _
    (fine_valid _) (fine_valid _)
  · ac_rfl
  · rw [fine_span,fine_span]; ac_rfl
  · rw [fine_span]; exact Nat.mul_le_mul_right _ bound
  · exact size_budget I d k n hd hn
  · exact size_budget I d k m hd hm

def subName (I : Input) (d u h : Nat) (hd : 0<d) (bound : h≤d) : Name where
  value n := subApprox I d u h n hd
  cauchy := fun k => ⟨k,fun n m hn hm => subAgreement I d u h k n m hd bound hn hm⟩

theorem sub_join_stage (I : Input) (d u a b n k : Nat) (hd : 0<d) :
    close k (subApprox I d u (a+b) n hd)
      (fractionAdd (subApprox I d u a n hd) (subApprox I d (u+a) b n hd)) := by
  let s := count I n
  let f := grid (I.value (d*s)) (d*s)
  let D := Int.ofNat (d*s*prefixDen (I.value (d*s)) (d*s))
  let p := fineCells (a*s)
  let q := fineCells (b*s)
  have t : tagged f (u*s) (fineCells ((a+b)*s)) =
      tagged f (u*s) p+tagged f ((u+a)*s) q := by
    rw [Nat.add_mul,fine_append,tagged_append,fine_span,Nat.add_mul]
  rw [close_view]
  unfold cross
  simp only [subApprox,fractionAdd]
  let P := tagged f (u*s) p
  let Q := tagged f ((u+a)*s) q
  change -denom _ _ ≤ Int.ofNat k * (tagged f (u*s) (fineCells ((a+b)*s)) *
      Int.ofNat ((d*s*prefixDen (I.value (d*s)) (d*s))*(d*s*prefixDen (I.value (d*s)) (d*s))) -
        (P*D+Q*D)*D) ∧
    Int.ofNat k * (tagged f (u*s) (fineCells ((a+b)*s)) *
      Int.ofNat ((d*s*prefixDen (I.value (d*s)) (d*s))*(d*s*prefixDen (I.value (d*s)) (d*s))) -
        (P*D+Q*D)*D) ≤ denom _ _
  rw [t]
  have exactZero : (P+Q)*Int.ofNat ((d*s*prefixDen (I.value (d*s)) (d*s))*(d*s*prefixDen (I.value (d*s)) (d*s))) -
        (P*D+Q*D)*D=0 := by
    rw [ofMul]
    change (P+Q)*(D*D)-(P*D+Q*D)*D=0
    rw [←Int.add_mul P Q D,Int.mul_assoc,Int.sub_self]
  rw [exactZero,Int.mul_zero]
  exact ⟨Int.neg_nonpos_of_nonneg (denom_nonneg _ _),denom_nonneg _ _⟩

theorem sub_join_name (I : Input) (d u a b : Nat) (hd : 0<d) (hab : a+b≤d)
    (ha : a≤d) (hb : b≤d) :
    EqName (subName I d u (a+b) hd hab) (addName (subName I d u a hd ha) (subName I d (u+a) b hd hb)) :=
  fun k => ⟨0,fun n _ => sub_join_stage I d u a b n k hd⟩

theorem sub_join_class (I : Input) (d u a b : Nat) (hd : 0<d) (hab : a+b≤d)
    (ha : a≤d) (hb : b≤d) :
    (Quotient.mk nameSetoid (subName I d u (a+b) hd hab)) =
      addClass (Quotient.mk nameSetoid (subName I d u a hd ha))
        (Quotient.mk nameSetoid (subName I d (u+a) b hd hb)) :=
  Quotient.sound (sub_join_name I d u a b hd hab ha hb)

#print axioms subAgreement
#print axioms sub_join_class
end RationalMesh
