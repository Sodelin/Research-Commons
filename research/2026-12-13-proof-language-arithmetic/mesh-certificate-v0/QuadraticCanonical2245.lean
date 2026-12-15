import RootPanelRecode2240
import QuadraticVertexMonotone2240
set_option autoImplicit false
namespace CoefficientPole.QuadraticCanonical2245
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open ListDegree (lastDegree last_exact coefficients)
open AdjacentSplice (Same)
open BernsteinRawQuadratic (row)
open RawQuadraticVertex2210 (vertex stockQuad)
open RawNumeratorZero (stock)

def discriminant (c l q : Int) : Int := l*l-4*q*c

theorem completeSquare (c l q v d : Int) :
    (2*q*v+l*d)*(2*q*v+l*d)-(discriminant c l q)*(d*d) =
      (4*q)*(c*d*d+l*v*d+q*v*v) := by
  simp only [Int.add_mul,Int.mul_add,discriminant,Int.sub_mul]
  have A : (2*q*v)*(2*q*v) = (4*q)*(q*v*v) := by
    rw [show (4:Int)=2*2 by decide]; ac_rfl
  have B : (l*d)*(l*d) = (l*l)*(d*d) := by ac_rfl
  have C : (2*q*v)*(l*d) = (2*q)*(l*v*d) := by ac_rfl
  have E : (l*d)*(2*q*v) = (2*q)*(l*v*d) := by ac_rfl
  have F : (4*q)*(l*v*d) = (2*q)*(l*v*d)+(2*q)*(l*v*d) := by
    rw [show (4:Int)=2+2 by decide,Int.add_mul,Int.add_mul]
  rw [A,B,C,E,F,show (4*q*c)*(d*d)=(4*q)*(c*d*d) by ac_rfl]
  omega

theorem vertex_zero_iff (p : Row) (c l q : Int) (C : p.num=[c,l,q]) (Q : q≠0) :
    (read p (vertex l q Q)).v=0 ↔ discriminant c l q=0 := by
  let x := vertex l q Q
  have S : 2*q*x.v+l*x.d=0 := by
    rw [Int.add_comm]
    exact QuadraticVertexMonotone2240.station l q Q
  have T := completeSquare c l q x.v x.d
  rw [S,Int.zero_mul,Int.zero_sub] at T
  have D : x.d*x.d≠0 := Int.ne_of_gt (Int.mul_pos x.pos x.pos)
  have M : 4*q≠0 := fun H => Q ((Int.mul_eq_zero.mp H).resolve_left (by decide))
  constructor
  · intro R
    have E := (RawNumeratorZero.fractionFree (p:=p) x).mpr R
    rw [C,stockQuad] at E
    have V := (Int.mul_eq_zero.mp E).resolve_left (Int.ne_of_gt x.pos)
    rw [V,Int.mul_zero] at T
    exact (Int.mul_eq_zero.mp (Int.neg_eq_zero.mp T)).resolve_right D
  · intro Z
    apply (RawNumeratorZero.fractionFree (p:=p) x).mp
    rw [C,stockQuad]
    rw [Z,Int.zero_mul,Int.neg_zero] at T
    rw [(Int.mul_eq_zero.mp T.symm).resolve_left M,Int.mul_zero]

/-- Removing arbitrarily many trailing zeros preserves the exact canonical
    coefficient triple, not just its function up to pointwise equality. -/
theorem trailing (c l q : Int) (Q : q≠0) (t : List Int)
    (T : ∀ n, coefficients t n=0) :
    RawExactDegree.compact ([c,l,q]++t)=[c,l,q] := by
  have H : lastDegree ([c,l,q]++t)=some 2 := (last_exact _ _).mpr
    ⟨by intro i I
        cases i with
        | zero => omega
        | succ i =>
          cases i with
          | zero => omega
          | succ i =>
            cases i with
            | zero => omega
            | succ i => exact T i,
      Q⟩
  unfold RawExactDegree.compact
  rw [H]
  simp [MasonLeadTrim.trim]

def canonical (p : Row) (c l q : Int) : Row :=
  row c l q (CompactEagerFTC.compact p).den (CompactEagerFTC.positive p)

theorem canonical_eq (p : Row) (c l q : Int) (H : (CompactEagerFTC.compact p).num=[c,l,q]) :
    canonical p c l q = CompactEagerFTC.compact p := by
  have EQ (r : Row) (Z : 0<r.den) (J : r.num=[c,l,q]) : row c l q r.den Z=r := by
    cases r with
    | mk n z live =>
      change n=[c,l,q] at J
      subst n
      rfl
  exact EQ _ (CompactEagerFTC.positive p) H

theorem canonicalRead (p : Row) (c l q : Int) (H : (CompactEagerFTC.compact p).num=[c,l,q])
    (x : Value) : Same (read (canonical p c l q) x) (read p x) := by
  rw [canonical_eq p c l q H]
  exact CompactEagerFTC.sameRead p x

theorem original_vertex_zero_iff (p : Row) (c l q : Int) (H : (CompactEagerFTC.compact p).num=[c,l,q])
    (Q : q≠0) : (read p (vertex l q Q)).v = 0 ↔ discriminant c l q=0 :=
  (MasonSupportZero.zeroRecode (canonicalRead p c l q H _)).symm.trans
    (vertex_zero_iff (canonical p c l q) c l q rfl Q)

theorem vertex_exact (c l q : Int) (Q : q≠0) :
    let x := vertex l q Q
    (4*q)*BernsteinWindow.quad c l q x.d x.v =
      -(discriminant c l q)*(x.d*x.d) := by
  dsimp only
  have T := completeSquare c l q (vertex l q Q).v (vertex l q Q).d
  rw [Int.add_comm (2*q*(vertex l q Q).v),QuadraticVertexMonotone2240.station l q Q,
    Int.zero_mul,Int.zero_sub,←Int.neg_mul] at T
  exact T.symm

theorem negativeDisc_noRational (p : Row) (c l q : Int) (C : p.num=[c,l,q])
    (D : discriminant c l q<0) (x : Value) : (read p x).v≠0 := by
  intro R
  have T := (RawNumeratorZero.fractionFree (p:=p) x).mpr R
  rw [C,stockQuad] at T
  have V := (Int.mul_eq_zero.mp T).resolve_left (Int.ne_of_gt x.pos)
  have E := completeSquare c l q x.v x.d
  rw [V,Int.mul_zero] at E
  have L := Int.mul_neg_of_neg_of_pos D (Int.mul_pos x.pos x.pos)
  have M (n : Int) : 0≤n*n := by
    by_cases H : n<0
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg H H)
    · exact Int.mul_nonneg (Int.le_of_not_gt H) (Int.le_of_not_gt H)
  have S := M (2*q*x.v+l*x.d)
  omega

theorem normalizeDegree (p : Row) :
    lastDegree (NormalizeStock2020.normalize p).num = lastDegree p.num := by
  unfold NormalizeStock2020.normalize
  split
  · change lastDegree (p.num.map (fun c => -c)) = lastDegree p.num
    have N := BernsteinHomogeneous2120.lastScale (-1) (by decide) p.num
    simpa only [Int.neg_one_mul] using N
  · rfl

theorem compactDegree (p : Row) (n : Nat) (H : lastDegree p.num=some n) :
    lastDegree (CompactEagerFTC.compact p).num=some n := by
  have N := (normalizeDegree p).trans H
  have D := (last_exact _ _).mp N
  apply (last_exact _ _).mpr
  change IntegerDegree.Degree (coefficients (RawExactDegree.compact (NormalizeStock2020.normalize p).num)) n
  exact ⟨fun j J => (RawExactDegree.coeff _ j).trans (D.1 j J),
    fun E => D.2 ((RawExactDegree.coeff _ n).symm.trans E)⟩

theorem recognizes (p : Row) (H : lastDegree p.num=some 2) :
    ∃ c l q, (CompactEagerFTC.compact p).num=[c,l,q] ∧ q≠0 := by
  let r := (CompactEagerFTC.compact p).num
  have N : r.length=3 := by
    change (RawExactDegree.compact (NormalizeStock2020.normalize p).num).length=3
    rw [RawExactDegree.exactLength,normalizeDegree,H]
  have Q : coefficients r 2≠0 := ((last_exact _ _).mp (compactDegree p 2 H)).2
  change ∃ c l q, r=[c,l,q] ∧ q≠0
  generalize E : r = s at N Q ⊢
  cases s with
  | nil => simp at N
  | cons c s =>
    cases s with
    | nil => simp at N
    | cons l t =>
      cases t with
      | nil => simp at N
      | cons q u =>
        cases u with
        | nil => exact ⟨c,l,q,rfl,Q⟩
        | cons w ws => simp at N

#print axioms recognizes
#print axioms compactDegree
#print axioms vertex_exact
#print axioms negativeDisc_noRational
#print axioms completeSquare
#print axioms vertex_zero_iff
#print axioms trailing
#print axioms canonicalRead
#print axioms original_vertex_zero_iff
end CoefficientPole.QuadraticCanonical2245
