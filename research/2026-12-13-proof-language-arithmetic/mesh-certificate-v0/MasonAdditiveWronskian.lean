import MasonGlobalWronskianTransport1220
set_option autoImplicit false
namespace CoefficientPole.AdditiveWronskian
open CenteredWronskian (wronskian)
open IntegerHost (rules)
open OrdinaryProduct (derivative)
open IntegerCenter (centered)
open IntegerRowArithmetic (plus plus_coeff center_plus)
open GlobalWronskianRow (row coefficient)
open GlobalWronskianTransport (center_global)
open ListDegree (coefficients)
open PairArithmetic (distribute subJoin comm flipSum)

def addSeries (p q : Series Int) : Series Int := fun n=>p n+q n

private theorem zeroAdd (x : Int) : 0+x=x := (comm _ _).trans (Int.add_zero _)

theorem diff_add (p q : Series Int) (k : Nat) :
    derivative rules (addSeries p q) k=addSeries (derivative rules p) (derivative rules q) k :=
  distribute _ _ _

theorem respects (p q a b : Series Int) (l : ∀ i,p i=a i) (r : ∀ i,q i=b i) (k : Nat) :
    wronskian p q k=wronskian a b k := by
  have diff {x y : Series Int} (e : ∀ i,x i=y i) (i : Nat) :
      derivative rules x i=derivative rules y i :=
    congrArg (fun z : Int=>Int.ofNat (i+1)*z) (e (i+1))
  have L := IntegerConvolution.congruence (derivative rules p) (derivative rules a) q b (diff l) r k
  have R := IntegerConvolution.congruence p a (derivative rules q) (derivative rules b) l (diff r) k
  unfold wronskian
  change mul rules (derivative rules p) q k=mul rules (derivative rules a) b k at L
  change mul rules p (derivative rules q) k=mul rules a (derivative rules b) k at R
  rw [L,R]

theorem right_add (p q t : Series Int) (k : Nat) :
    wronskian p (addSeries q t) k=wronskian p q k+wronskian p t k := by
  have a := IntegerConvolution.add_right (derivative rules p) q t k
  have changeD := IntegerConvolution.congruence p p (derivative rules (addSeries q t))
    (addSeries (derivative rules q) (derivative rules t)) (fun _=>rfl) (diff_add q t) k
  have b := changeD.trans (IntegerConvolution.add_right p (derivative rules q) (derivative rules t) k)
  change mul rules (derivative rules p) (addSeries q t) k=
    mul rules (derivative rules p) q k+mul rules (derivative rules p) t k at a
  change mul rules p (derivative rules (addSeries q t)) k=
    mul rules p (derivative rules q) k+mul rules p (derivative rules t) k at b
  unfold wronskian
  rw [a,b,subJoin]

theorem left_add (p q t : Series Int) (k : Nat) :
    wronskian (addSeries p q) t k=wronskian p t k+wronskian q t k := by
  have changeD := IntegerConvolution.congruence (derivative rules (addSeries p q))
    (addSeries (derivative rules p) (derivative rules q)) t t (diff_add p q) (fun _=>rfl) k
  have a := changeD.trans (IntegerConvolution.add_left (derivative rules p) (derivative rules q) t k)
  have b := IntegerConvolution.add_left p q (derivative rules t) k
  change mul rules (derivative rules (addSeries p q)) t k=
    mul rules (derivative rules p) t k+mul rules (derivative rules q) t k at a
  change mul rules (addSeries p q) (derivative rules t) k=
    mul rules p (derivative rules t) k+mul rules q (derivative rules t) k at b
  unfold wronskian
  rw [a,b,subJoin]

theorem self_zero (p : Series Int) (k : Nat) : wronskian p p k=0 := by
  unfold wronskian
  have h : mul rules (derivative rules p) p k=mul rules p (derivative rules p) k :=
    IntegerConvolution.commutative _ _ _
  rw [h]
  exact PairArithmetic.diag _

theorem reverse_sign (p q : Series Int) (k : Nat) : wronskian q p k= -wronskian p q k := by
  unfold wronskian
  have h : mul rules (derivative rules q) p k=mul rules p (derivative rules q) k :=
    IntegerConvolution.commutative _ _ _
  have j : mul rules q (derivative rules p) k=mul rules (derivative rules p) q k :=
    IntegerConvolution.commutative _ _ _
  rw [h,j]
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.neg_neg,comm]

theorem triple (a b c : Series Int) (relation : ∀ k,c k=a k+b k) (k : Nat) :
    wronskian a c k=wronskian a b k ∧ wronskian c b k=wronskian a b k := by
  have L := respects a c a (addSeries a b) (fun _=>rfl) relation k
  have R := respects c b (addSeries a b) b relation (fun _=>rfl) k
  have l := L.trans (right_add a a b k)
  have r := R.trans (left_add a b b k)
  rw [self_zero,zeroAdd] at l
  rw [self_zero,Int.add_zero] at r
  exact ⟨l,r⟩

theorem row_triple (a b : List Int) (k : Nat) :
    coefficients (row a (plus a b)) k=coefficients (row a b) k ∧
    coefficients (row (plus a b) b) k=coefficients (row a b) k := by
  have e := triple (coefficients a) (coefficients b) (coefficients (plus a b)) (plus_coeff a b) k
  exact ⟨(coefficient _ _ _).trans (e.1.trans (coefficient _ _ _).symm),
    (coefficient _ _ _).trans (e.2.trans (coefficient _ _ _).symm)⟩

theorem centered_rows (s : Int) (a b : List Int) (k : Nat) :
    centered s (row a (plus a b)) k=centered s (row a b) k ∧
    centered s (row (plus a b) b) k=centered s (row a b) k := by
  have e := triple (centered s a) (centered s b) (centered s (plus a b)) (center_plus s a b) k
  exact ⟨(center_global _ _ _ _).trans (e.1.trans (center_global _ _ _ _).symm),
    (center_global _ _ _ _).trans (e.2.trans (center_global _ _ _ _).symm)⟩

theorem owner_orientations (a b c : Series Int) (relation : ∀ k,c k=a k+b k) (k : Nat) :
    wronskian a c k=wronskian a b k ∧ wronskian c b k=wronskian a b k ∧
    wronskian b c k= -wronskian a b k ∧ wronskian c a k= -wronskian a b k := by
  have e := triple a b c relation k
  exact ⟨e.1,e.2,(reverse_sign c b k).trans (congrArg Neg.neg e.2),
    (reverse_sign a c k).trans (congrArg Neg.neg e.1)⟩

#print axioms right_add
#print axioms left_add
#print axioms triple
#print axioms centered_rows
#print axioms owner_orientations
end CoefficientPole.AdditiveWronskian

