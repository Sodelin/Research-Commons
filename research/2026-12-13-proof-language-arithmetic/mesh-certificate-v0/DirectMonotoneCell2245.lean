import UniqueCellProducer2240
set_option autoImplicit false
namespace CoefficientPole.DirectMonotoneCell2245
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open PolynomialDecisionNamed2200 (NamedRoot)
open NamedRootUniquenessInterface2225 (Unique)
open NamedRootPanel2235 (Panel stock)
open PoleFixture (In)
open RawQuadraticVertex2210 (vertex)
open BernsteinRawQuadratic (row)
open WindowSlope (le)
open CutAudit (lt)

def Inc (p : Row) (a b : Value) : Prop :=
  ∀ x y, In a b x → In a b y → lt x y → lt (read p x) (read p y)
def Dec (p : Row) (a b : Value) : Prop :=
  ∀ x y, In a b x → In a b y → lt x y → lt (read p y) (read p x)
def Monotone (p : Row) (a b : Value) : Prop := Inc p a b ∨ Dec p a b

theorem unique (p : Row) {a b : Value} (AB : le a b) (H : Monotone p a b) : Unique p a b := by
  rcases H with H|H
  · exact fun _ _ A B => NamedRootIsolation2225.strictCoincide p AB H A.1 B.1 A.2 B.2
  · exact fun _ _ A B => QuadraticVertexMonotone2240.strictDecreasingUnique p AB H A.1 B.1 A.2 B.2

theorem weakInc (p : Row) {a b x y : Value} (H : Inc p a b) (X : In a b x) (Y : In a b y)
    (O : le x y) : le (read p x) (read p y) := by
  by_cases E : x.v*y.d < y.v*x.d
  · exact Int.le_of_lt (H x y X Y E)
  · have Q : AdjacentSplice.Same x y := Int.le_antisymm O (Int.le_of_not_gt E)
    have E : (read p x).v*(read p y).d = (read p y).v*(read p x).d := MasonRootFiber.readInput p Q
    unfold le
    rw [E]
    exact Int.le_refl _

theorem weakDec (p : Row) {a b x y : Value} (H : Dec p a b) (X : In a b x) (Y : In a b y)
    (O : le x y) : le (read p y) (read p x) := by
  by_cases E : x.v*y.d < y.v*x.d
  · exact Int.le_of_lt (H x y X Y E)
  · have Q : AdjacentSplice.Same x y := Int.le_antisymm O (Int.le_of_not_gt E)
    have E : (read p y).v*(read p x).d = (read p x).v*(read p y).d := MasonRootFiber.readInput p Q.symm
    unfold le
    rw [E]
    exact Int.le_refl _

theorem sameSign (p : Row) {a b : Value} (AB : le a b) (H : Monotone p a b)
    (S : (0<(read p a).v ∧ 0<(read p b).v) ∨ ((read p a).v<0 ∧ (read p b).v<0)) :
    ¬NamedRoot p a b := by
  have A : In a b a := ⟨Int.le_refl _,AB⟩
  have B : In a b b := ⟨AB,Int.le_refl _⟩
  apply (PolynomialDecisionNamed2200.exact p a b AB).mpr
  rcases H with H|H <;> rcases S with S|S
  · exact ⟨_,(read p a).pos,(BernsteinLocalMargin2140.named_away_iff p a b _).mpr
      (fun x X => FiniteGuardReadout.above S.1 (weakInc p H A X X.1))⟩
  · exact ⟨_,(read p b).pos,(BernsteinLocalMargin2140.named_away_iff p a b _).mpr
      (fun x X => FiniteGuardReadout.below (by omega : 0< -(read p b).v) (weakInc p H X B X.2))⟩
  · exact ⟨_,(read p b).pos,(BernsteinLocalMargin2140.named_away_iff p a b _).mpr
      (fun x X => FiniteGuardReadout.above S.2 (weakDec p H X B X.2))⟩
  · exact ⟨_,(read p a).pos,(BernsteinLocalMargin2140.named_away_iff p a b _).mpr
      (fun x X => FiniteGuardReadout.below (by omega : 0< -(read p a).v) (weakDec p H A X X.1))⟩

def direct (p : Row) (a b : Value) (AB : le a b) (H : Monotone p a b) : Panel p a b :=
  let A := (read p a).v
  let B := (read p b).v
  let U := unique p AB H
  if L : A=0 then .isolated AB (NamedRootUniquenessInterface2225.isolatedOfRoot p a b
    (PolynomialDecisionNamed2200.exactZeroBridge p a b a AB ⟨Int.le_refl _,AB⟩ L) U)
  else if R : B=0 then .isolated AB (NamedRootUniquenessInterface2225.isolatedOfRoot p a b
    (PolynomialDecisionNamed2200.exactZeroBridge p a b b AB ⟨AB,Int.le_refl _⟩ R) U)
  else if F : (A≤0 ∧ 0≤B) ∨ (0≤A ∧ B≤0) then
    .isolated AB (NamedRootUniquenessInterface2225.isolatedOfRoot p a b
      (RawEndpointFast2205.opposite p a b AB F) U)
  else .empty AB (sameSign p AB H (by
    by_cases AP : 0<A
    · exact .inl ⟨AP,Int.lt_of_not_ge (fun BN => F (.inr ⟨Int.le_of_lt AP,BN⟩))⟩
    · have AN : A<0 := Int.lt_of_not_ge (fun N => L (Int.le_antisymm (Int.le_of_not_gt AP) N))
      exact .inr ⟨AN,Int.lt_of_not_ge (fun BP => F (.inl ⟨Int.le_of_lt AN,BP⟩))⟩))

theorem exactEndpointCount (p : Row) (a b : Value) (AB : le a b) (H : Monotone p a b) :
    stock (direct p a b AB H) =
      if ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0) then 1 else 0 := by
  unfold direct
  dsimp only
  split
  · next E =>
    have F : ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0) := by
      rcases Int.le_total (read p b).v 0 with N|N
      · exact .inr ⟨by rw [E]; exact Int.le_refl _,N⟩
      · exact .inl ⟨by rw [E]; exact Int.le_refl _,N⟩
    rw [if_pos F]
    rfl
  · split
    · next E =>
      have F : ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0) := by
        rcases Int.le_total (read p a).v 0 with N|N
        · exact .inl ⟨N,by rw [E]; exact Int.le_refl _⟩
        · exact .inr ⟨N,by rw [E]; exact Int.le_refl _⟩
      rw [if_pos F]
      rfl
    · split
      · rfl
      · rfl

theorem left (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value)
    (L : le b (vertex l q N)) : Monotone (row c l q z Z) a b := by
  rcases Int.lt_or_gt_of_ne N with Q|Q
  · exact .inl (fun x y _ Y O => QuadraticVertexMonotone2240.concaveLeft c l q z Z Q x y
      (BernsteinDyadicCenter2155.trans Y.2 L) O)
  · exact .inr (fun x y _ Y O => QuadraticVertexMonotone2240.convexLeft c l q z Z Q x y
      (BernsteinDyadicCenter2155.trans Y.2 L) O)

theorem right (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value)
    (R : le (vertex l q N) a) : Monotone (row c l q z Z) a b := by
  rcases Int.lt_or_gt_of_ne N with Q|Q
  · exact .inr (fun x y X _ O => QuadraticVertexMonotone2240.concaveRight c l q z Z Q x y
      (BernsteinDyadicCenter2155.trans R X.1) O)
  · exact .inl (fun x y X _ O => QuadraticVertexMonotone2240.convexRight c l q z Z Q x y
      (BernsteinDyadicCenter2155.trans R X.1) O)

def splitFast (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value)
    (L : le a (vertex l q N)) (R : le (vertex l q N) b)
    (S : (read (row c l q z Z) (vertex l q N)).v≠0) : Panel (row c l q z Z) a b :=
  NamedRootPointPanel2235.pointSplit L R S
    (direct _ _ _ L (left c l q z Z N _ _ (Int.le_refl _)))
    (direct _ _ _ R (right c l q z Z N _ _ (Int.le_refl _)))


/-- Complete arbitrary-window quadratic producer except when the admitted
vertex itself is a root. Exterior vertices need no test at all. -/
def exteriorOrNonzeroVertex (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value)
    (AB : le a b) (S : In a b (vertex l q N) → (read (row c l q z Z) (vertex l q N)).v≠0) :
    Panel (row c l q z Z) a b :=
  let v := vertex l q N
  if L : b.v*v.d ≤ v.v*b.d then
    direct _ _ _ AB (left c l q z Z N _ _ L)
  else if R : v.v*a.d ≤ a.v*v.d then
    direct _ _ _ AB (right c l q z Z N _ _ R)
  else
    let al := Int.le_of_lt (Int.lt_of_not_ge R)
    let rb := Int.le_of_lt (Int.lt_of_not_ge L)
    splitFast c l q z Z N a b al rb (S ⟨al,rb⟩)

#print axioms exteriorOrNonzeroVertex
open MovingWindow (atom)
theorem irrationalPairFast :
    stock (splitFast 1 (-8) 8 1 (by decide) (by decide) (atom 0) (atom 1)
      (by decide) (by decide) (by decide)) = 2 := by decide

#print axioms sameSign
#print axioms direct
#print axioms exactEndpointCount
#print axioms splitFast
#print axioms irrationalPairFast
end CoefficientPole.DirectMonotoneCell2245
