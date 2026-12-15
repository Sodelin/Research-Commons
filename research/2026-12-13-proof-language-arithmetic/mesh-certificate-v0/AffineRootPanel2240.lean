import FiniteRootCardinality2235
set_option autoImplicit false
namespace CoefficientPole.AffineRootPanel2240
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinRawQuadratic (row)
open PoleFixture (In)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open RelationalTail (Family)
open WindowSlope (le)
open NamedRootUniquenessInterface2225 (RootAt Unique Isolated)
open NamedRootPanel2235 (Panel stock)
open PolynomialDecisionNamed2200 (NamedRoot)

def candidate (c l : Int) (N : l ≠ 0) : Value :=
  if L : 0<l then ⟨-c,l,L⟩
  else ⟨c,-l,Int.neg_pos_of_neg (by omega : l<0)⟩

theorem numerator (c l z : Int) (Z : 0<z) (N : l≠0) :
    (read (row c l 0 z Z) (candidate c l N)).v = 0 := by
  let x := candidate c l N
  have E := (QuadraticSlope2225.read_fields c l 0 z Z x.d x.v x.pos).1
  have XX : QuadraticSlope2225.location x.d x.pos x.v = x := by cases x; rfl
  rw [XX] at E
  change (read (row c l 0 z Z) x).v = 0
  rw [E]
  have Q : c*x.d + l*x.v=0 := by
    dsimp only [x,candidate]
    split <;> simp [Int.mul_neg,Int.neg_mul,Int.mul_comm] <;> omega
  unfold BernsteinWindow.quad
  simp only [Int.zero_mul,Int.add_zero]
  have A : c*x.d*x.d+l*x.v*x.d=(c*x.d+l*x.v)*x.d := (Int.add_mul _ _ _).symm
  rw [A,Q,Int.zero_mul,Int.mul_zero,Int.mul_zero]

private theorem rise (l : Int) (L : 0<l) (a : Value) :
    a.d ≤ 1*(l*a.d+2*(0:Int)*a.v) := by
  simp only [Int.mul_zero,Int.zero_mul,Int.add_zero,Int.one_mul]
  simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right
    (show (1:Int)≤l from L) (Int.le_of_lt a.pos)

theorem unique (c l z : Int) (Z : 0<z) (N : l≠0) (a b : Value) (AB : le a b) :
    Unique (row c l 0 z Z) a b := by
  apply NamedRootUniquenessInterface2225.uniqueOfSeparation _ _ _ AB
  by_cases L : 0<l
  · exact QuadraticIsolatedRoots2225.increasing c l 0 z Z a b 1 (by decide)
      (rise l L a) (rise l L b)
  · have M : 0< -l := by omega
    exact QuadraticIsolatedRoots2225.decreasing c l 0 z Z a b 1 (by decide)
      (rise (-l) M a) (rise (-l) M b)

theorem rationalRoot (c l z : Int) (Z : 0<z) (N : l≠0) (a b : Value)
    (I : In a b (candidate c l N)) :
    RootAt (row c l 0 z Z) a b (constant (candidate c l N)) :=
  ⟨BernsteinLocalMargin2140.rationalCenter I,
    BernsteinConstantZero2200.rational_named_zero _ a b _ I (numerator c l z Z N)⟩
private theorem chain {x y z : Value} (A : le x y) (B : le y z) : le x z := by
  have A' := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt z.pos)
  have B' := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt x.pos)
  unfold le at *
  exact Int.le_of_mul_le_mul_right (show (x.v*z.d)*y.d ≤ (z.v*x.d)*y.d from
    Int.le_trans (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using A')
      (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using B')) y.pos

private theorem widenCenter {X : Family} {a b c d : Value} (A : le a c) (B : le d b)
    (H : Center c d X) : Center a b X := by
  refine ⟨H.1,H.2.1,?_,?_⟩
  · intro t T
    apply H.2.2.1
    unfold CutAudit.lt at *
    have U := Int.mul_lt_mul_of_pos_right T c.pos
    have V := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt t.pos)
    apply Int.lt_of_mul_lt_mul_right (a := a.d) _ (Int.le_of_lt a.pos)
    exact Int.lt_of_lt_of_le (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using U)
      (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using V)
  · intro t T
    apply H.2.2.2
    unfold CutAudit.lt at *
    have U := Int.mul_le_mul_of_nonneg_right B (Int.le_of_lt t.pos)
    have V := Int.mul_lt_mul_of_pos_right T d.pos
    apply Int.lt_of_mul_lt_mul_right (a := b.d) _ (Int.le_of_lt b.pos)
    exact Int.lt_of_le_of_lt (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using U)
      (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using V)

theorem allRoots (c l z : Int) (Z : 0<z) (N : l≠0) (a b : Value) (AB : le a b)
    (X : Family) (H : RootAt (row c l 0 z Z) a b X) :
    Agree X (constant (candidate c l N)) := by
  let q := candidate c l N
  let lo := if le a q then a else q
  let hi := if le q b then b else q
  have qa : le lo q := by dsimp only [lo]; split <;> rename_i L; exact L; exact Int.le_refl _
  have qb : le q hi := by dsimp only [hi]; split <;> rename_i R; exact R; exact Int.le_refl _
  have A : le lo a := by
    dsimp only [lo]
    split
    · exact Int.le_refl _
    · exact Int.le_of_lt (Int.lt_of_not_ge ‹¬le a q›)
  have B : le b hi := by
    dsimp only [hi]
    split
    · exact Int.le_refl _
    · exact Int.le_of_lt (Int.lt_of_not_ge ‹¬le q b›)
  have O := chain qa qb
  have W := (NamedRootWindow2230.root_iff (row c l 0 z Z) lo hi a b X
    (fun _ I => ⟨chain A I.1,chain I.2 B⟩) O AB (widenCenter A B H.1) H.1).mpr H
  exact unique c l z Z N lo hi O X _ W (rationalRoot c l z Z N lo hi ⟨qa,qb⟩)

theorem iffInside (c l z : Int) (Z : 0<z) (N : l≠0) (a b : Value) (AB : le a b) :
    NamedRoot (row c l 0 z Z) a b ↔ In a b (candidate c l N) := by
  constructor
  · rintro ⟨X,C,R⟩
    exact QuadraticIrrationalAudit2230.rational_agree_in C (allRoots c l z Z N a b AB X ⟨C,R⟩)
  · intro I
    exact ⟨_,(rationalRoot c l z Z N a b I).1,(rationalRoot c l z Z N a b I).2⟩

def compile (c l z : Int) (Z : 0<z) (N : l≠0) (a b : Value) (AB : le a b) :
    Panel (row c l 0 z Z) a b :=
  letI : Decidable (In a b (candidate c l N)) := by unfold In le; infer_instance
  if H : In a b (candidate c l N) then
    .isolated AB (NamedRootUniquenessInterface2225.isolatedOfRoot _ _ _
      ((iffInside c l z Z N a b AB).mpr H) (unique c l z Z N a b AB))
  else .empty AB (fun R => H ((iffInside c l z Z N a b AB).mp R))

theorem output (c l z : Int) (Z : 0<z) (N : l≠0) (a b : Value) (AB : le a b) :
    (stock (compile c l z Z N a b AB)=1 ↔ In a b (candidate c l N)) ∧
      (stock (compile c l z Z N a b AB)=0 ↔ ¬ In a b (candidate c l N)) := by
  unfold compile
  split <;> simp_all [stock]

#print axioms numerator
#print axioms allRoots
#print axioms iffInside
#print axioms compile
#print axioms output
end CoefficientPole.AffineRootPanel2240
