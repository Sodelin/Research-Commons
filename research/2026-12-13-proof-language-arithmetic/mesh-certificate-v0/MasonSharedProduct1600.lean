import MasonExternalSparseEquiv1540
import MasonDisjointCanonical1555
set_option autoImplicit false
namespace CoefficientPole.MasonSharedProduct
open StockSparseBasis (Entry taggedProduct)
open StockSparsePadding (Shape)
open MasonExternalSparse (Packet actual_iff external_agrees)
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open SignedOrderCore PairArithmetic
open IntegerVanishing (product_nonzero)
open StockPolynomialPacking (Bezout)

/-- All factor rows are shared, in the same relative order, but their
    positive multiplicities may differ. Add tags at matched positions. -/
inductive Overlap : List Entry → List Entry → List Entry → Type where
  | nil : Overlap [] [] []
  | cons {m n : Nat} {p : List Int} {xs ys zs : List Entry}
      (tail : Overlap xs ys zs) : Overlap ((m,p)::xs) ((n,p)::ys) ((m+n,p)::zs)

theorem mapped {a b c : List Entry} (R : Overlap a b c) :
    a.map Prod.snd=c.map Prod.snd := by
  induction R with
  | nil => rfl
  | cons R ih => exact congrArg (_::·) ih

theorem matched {a b c : List Entry} (R : Overlap a b c) (z : Entry) (Z : z∈c) :
    ∃ x y : Entry,x∈a ∧ y∈b ∧ z.1=x.1+y.1 ∧ z.2=x.2 := by
  induction R with
  | nil => cases Z
  | cons R ih =>
    cases Z with
    | head => exact ⟨_,_,.head _,.head _,rfl,rfl⟩
    | tail _ Z =>
      obtain ⟨x,y,h,j,e,f⟩ := ih Z
      exact ⟨x,y,.tail _ h,.tail _ j,e,f⟩

theorem ordered {a b c : List Entry} (R : Overlap a b c)
    (A : a.Pairwise (fun x y=>x.1<y.1)) (B : b.Pairwise (fun x y=>x.1<y.1)) :
    c.Pairwise (fun x y=>x.1<y.1) := by
  induction R with
  | nil => exact .nil
  | cons R ih =>
    cases A with
    | cons ao A =>
      cases B with
      | cons bo B =>
        refine .cons (fun z t=>?_) (ih A B)
        obtain ⟨x,y,e,f,h,_⟩ := matched R z t
        rw [h]
        exact Nat.add_lt_add (ao x e) (bo y f)

theorem shape {a b c : List Entry} {m n : Nat} (R : Overlap a b c)
    (A : Shape 1 m a) (B : Shape 1 n b) : Shape 1 (m+n) c := by
  refine ⟨fun z e=>?_,ordered R A.ordered B.ordered⟩
  obtain ⟨x,y,j,k,tag,row⟩ := matched R z e
  have h := A.members x j
  have g := B.members y k
  have h' := Nat.le_of_lt_succ (Nat.one_add m ▸ h.2.1)
  have g' := Nat.le_of_lt_succ (Nat.one_add n ▸ g.2.1)
  refine ⟨?_,?_,row.symm ▸ h.2.2⟩
  · rw [tag]
    exact Nat.le_trans h.1 (Nat.le_add_right _ _)
  · rw [tag,Nat.one_add]
    exact Nat.lt_succ_of_le (Nat.add_le_add h' g')

private theorem grid (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem powAdd (z : Int) (m n : Nat) : z^(m+n)=z^m*z^n := by
  induction n with
  | zero => exact (timesComm _ 1).trans (Int.one_mul _) |>.symm
  | succ n ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ z n,ih,slide]

private theorem powEval (p : List Int) (m : Nat) (x : Int) : eval x (power p m)=(eval x p)^m := by
  induction m with
  | zero =>
    change 1+x*0=1
    rw [Int.mul_zero,Int.add_zero]
  | succ m ih =>
    change eval x (product p (power p m))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

theorem eval_overlap {a b c : List Entry} (R : Overlap a b c) (x : Int) :
    eval x (taggedProduct c)=eval x (taggedProduct a)*eval x (taggedProduct b) := by
  induction R with
  | nil =>
    change 1+x*0=(1+x*0)*(1+x*0)
    rw [Int.mul_zero,Int.add_zero,Int.one_mul]
  | @cons m n p a b c R ih =>
    change eval x (product (power p (m+n)) (taggedProduct c))=
      eval x (product (power p m) (taggedProduct a))*eval x (product (power p n) (taggedProduct b))
    rw [product_eval,product_eval,product_eval,ih,powEval,powEval,powEval,powAdd,grid]

def packet {p q : List Int} {a b c : List Entry} (R : Overlap a b c)
    (A : Packet p a) (B : Packet q b) : Packet (product p q) c := by
  have M := mapped R
  refine ⟨M ▸ A.positivePrimitive,fun u e=>A.squarefreeRows u (M.symm ▸ e),
    M ▸ A.pairwiseRows,A.l*B.l,A.r*B.r,
    product_nonzero A.leftLive B.leftLive,product_nonzero A.rightLive B.rightLive,?_⟩
  apply eval_identifies
  intro x
  have I := FinitePolynomialPacking.eval_identical _ _ A.identity x
  have J := FinitePolynomialPacking.eval_identical _ _ B.identity x
  rw [scale_eval,scale_eval] at I J
  rw [scale_eval,scale_eval,product_eval,eval_overlap R,grid A.l B.l,I,J,grid A.r B.r]

theorem actual_overlap {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (a : MasonCompactReport.compute p=some A) (b : MasonCompactReport.compute q=some B)
    {c : List Entry} (R : Overlap A.entries B.entries c) :
    ∃ out : MasonCompactReport.Output (product p q),
      MasonCompactReport.compute (product p q)=some out ∧ out.entries=c := by
  obtain ⟨m,M,⟨P⟩⟩ := actual_iff.mp ⟨A,a,rfl⟩
  obtain ⟨n,N,⟨Q⟩⟩ := actual_iff.mp ⟨B,b,rfl⟩
  exact external_agrees (shape R M N) (packet R P Q)

/-- Any common exact root obstructs a cross-Bézout certificate. -/
theorem no_cross_at_root {p q : List Int} (x : Int)
    (A : eval x p=0) (B : eval x q=0) :
    ¬Nonempty (Bezout p q) := by
  intro ⟨D⟩
  apply D.live
  have Q := FinitePolynomialPacking.eval_identical _ _ D.exact x
  rw [plus_eval,product_eval,product_eval,A,B,zeroTimes,zeroTimes,Int.add_zero] at Q
  change 0=D.stock+x*0 at Q
  rw [Int.mul_zero,Int.add_zero] at Q
  exact Q.symm

theorem shared_fixture :
    (MasonCompactReport.compute (product [-1,1] [-1,1])).map (fun A=>A.entries)=some [(2,[-1,1])] := by rfl

theorem no_cross_fixture : ¬Nonempty (Bezout [-1,1] [-1,1]) := no_cross_at_root 1 rfl rfl

#print axioms eval_overlap
#print axioms shape
#print axioms packet
#print axioms actual_overlap
#print axioms no_cross_fixture
#print axioms shared_fixture
end CoefficientPole.MasonSharedProduct

