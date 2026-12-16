import FactorialSeries0405
set_option autoImplicit false
namespace CoefficientPole.FactorialIrrational0410
open ModulusZone (Value)
open RelationalTail (Late Lower Upper Sep Supply)
open FactorialSeries0405 (fact num defect factPos finiteTail partialSum name)
open NamedGraph (Agree constant)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore (weak mulPos positive)

theorem dividesFact {d n : Nat} (D : 0<d) (DN : d≤n) : (Int.ofNat d) ∣ fact n := by
  induction n with
  | zero => omega
  | succ n I =>
    change (Int.ofNat d) ∣ Int.ofNat (n+1)*fact n
    by_cases E : d=n+1
    · subst d
      exact ⟨fact n,rfl⟩
    · obtain ⟨k,K⟩ := I (by omega)
      exact ⟨Int.ofNat (n+1)*k,by rw [K]; ac_rfl⟩

def cap (n : Nat) : Value := ⟨num n+1,fact n,factPos n⟩
def midCap (n : Nat) : Value := ⟨2*num n+1,2*fact n,mulPos (positive 1) (factPos n)⟩

private theorem strictSep {p q : Value} (E : lt p q) : Sep (p.d*q.d) p q := by
  have D := mulPos p.pos q.pos
  simpa only [RelationalTail.Sep,Int.mul_one,Int.zero_add] using Int.mul_le_mul_of_nonneg_left ((SignedOrderCore.gap _ _).mp E) (weak D)

theorem lowerCut (n : Nat) : Lower name (partialSum n) := by
  let l := partialSum (n+1)
  have LT : lt (partialSum n) l := by
    have D := FactorialSeries0405.defectStep n n
    have E : defect n n = 0 := Int.sub_self _
    rw [E,Int.mul_zero,Int.zero_add] at D
    change num n*fact (n+1) < num (n+1)*fact n
    have D0 : 0 < defect n (n+1) := by rw [D]; exact factPos n
    unfold defect at D0
    omega
  have P : 0<(partialSum n).d*l.d := mulPos (factPos n) l.pos
  refine ⟨_,P,n+1,fun w W => ?_⟩
  have S := strictSep LT
  obtain ⟨m,M,E⟩ := W
  change w=partialSum m at E
  subst w
  have W0 : le l (partialSum m) := by
    have F := (finiteTail (n+1) m M).1
    change num (n+1)*fact m ≤ num m*fact (n+1)
    unfold defect at F
    omega
  exact CutMesh.right P W0 S

theorem upperCut {n : Nat} (N : 2≤n) : Upper name (cap n) := by
  have LT : lt (midCap n) (cap n) := by
    change (2*num n+1)*fact n<(num n+1)*(2*fact n)
    have P := factPos n
    rw [Int.add_mul,Int.add_mul,Int.one_mul,Int.one_mul,←Int.mul_assoc,Int.mul_comm (num n) 2,
      Int.mul_assoc 2 (num n) (fact n)]
    omega
  have S := strictSep LT
  have P : 0<(midCap n).d*(cap n).d := mulPos (midCap n).pos (cap n).pos
  refine ⟨_,P,n,fun w W => ?_⟩
  obtain ⟨m,M,E⟩ := W
  change w=partialSum m at E
  subst w
  have F := finiteTail n m M
  have G := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr N : (2:Int)≤Int.ofNat n) F.1
  have C : le (partialSum m) (midCap n) := by
    change num m*(2*fact n)≤(2*num n+1)*fact m
    have Z : 2*(num m*fact n-num n*fact m) ≤ fact m := by
      exact Int.le_trans G (Int.le_trans F.2 (by have := factPos n; omega))
    rw [Int.mul_sub] at Z
    rw [Int.mul_left_comm (num m) 2,Int.add_mul,Int.one_mul,Int.mul_assoc]
    omega
  exact CutMesh.left P C S

theorem noRational (q : Value) : ¬ Agree name (constant q) := by
  intro E
  let d := q.d.toNat
  let n := max 2 d
  have N : 2≤n := Nat.le_max_left _ _
  have DQ : Int.ofNat d=q.d := Int.toNat_of_nonneg (weak q.pos)
  have D : 0<d := by
    apply Nat.pos_of_ne_zero
    intro E
    rw [E] at DQ
    have P := q.pos
    omega
  obtain ⟨k,K⟩ := dividesFact D (Nat.le_max_right 2 d)
  rw [DQ] at K
  have FS : Supply (constant q) := fun i => ⟨q,i,Nat.le_refl _,rfl⟩
  have P := (FixedSorted.both FactorialSeries0405.supply FS E (partialSum n)).1.mp (lowerCut n)
  have Q := (FixedSorted.both FactorialSeries0405.supply FS E (cap n)).2.mp (upperCut N)
  obtain ⟨j,J,i,I⟩ := P
  obtain ⟨m,M,l,L⟩ := Q
  have F := RelationalTail.pos J (I q ⟨i,Nat.le_refl _,rfl⟩)
  have G := RelationalTail.pos M (L q ⟨l,Nat.le_refl _,rfl⟩)
  change num n*q.d<q.v*fact n at F
  change q.v*fact n<(num n+1)*q.d at G
  rw [K,Int.mul_left_comm q.v q.d,Int.mul_comm q.d (q.v*k)] at F G
  have FF := Int.lt_of_mul_lt_mul_right F (weak q.pos)
  have GG := Int.lt_of_mul_lt_mul_right G (weak q.pos)
  omega

#print axioms dividesFact
#print axioms lowerCut
#print axioms upperCut
#print axioms noRational
end CoefficientPole.FactorialIrrational0410
