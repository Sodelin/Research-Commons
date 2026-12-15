import BezoutPairedMargin2305
import NamedRootUniquenessInterface2225
set_option autoImplicit false
namespace CoefficientPole.LayerNamedMultiplicity2315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonRawMultiplicityBasis (Basis)
open MasonGuardBezout (intRow leftCoeff rightCoeff)
open MasonNestedPairwise (Apart Pick pairAt)
open RelationalTail (Family Late)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open NamedRootUniquenessInterface2225 (RootAt)
open MovingWindow (atom)
open RationalProgram (Away)
open BernsteinLocalMargin2140 (namedImage zeroSep)
open StockPolynomialPacking (Bezout)
open WindowSlope (le)
open ComputedGuardBudget (rowBound row_bound row_live)
open PoleFixture (In)

private theorem zeroTail {F : Family} (Z : Agree F (constant (atom 0))) {k : Int} (K : 0<k) :
    ∃ n, ∀ x, Late F n x → ¬Away k x := by
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree Z K
  refine ⟨n,fun x X H=>?_⟩
  have T := N x (atom 0) X ⟨n,Nat.le_refl _,rfl⟩
  exact ((zeroSep k _).mpr H).elim T.2 T.1

theorem bezoutDisjoint {f g : List Int} (B : Bezout f g) {a b : Value} (AB : le a b)
    {X : Family} (F : RootAt (intRow f) a b X) (G : RootAt (intRow g) a b X) : False := by
  let m := rowBound a b (leftCoeff B)
  let n := rowBound a b (rightCoeff B)
  have M : 0<m := row_live _ _ _
  have N : 0<n := row_live _ _ _
  obtain ⟨i,I⟩ := zeroTail F.2 (Int.mul_pos (show (0:Int)<2 by decide) M)
  obtain ⟨j,J⟩ := zeroTail G.2 (Int.mul_pos (show (0:Int)<2 by decide) N)
  obtain ⟨x,L,R,A,C⟩ := NamedContinuity.both AB F.1 (SignedOrderCore.positive i) (SignedOrderCore.positive j)
  have S := BezoutPairedMargin2305.dichotomy M N (BezoutPairedMargin2305.normalizedRows B x)
    (row_bound a b x (leftCoeff B) ⟨L,R⟩) (row_bound a b x (rightCoeff B) ⟨L,R⟩)
  exact S.elim (I _ ⟨i,Nat.le_refl _,x,⟨L,R⟩,A,rfl⟩) (J _ ⟨j,Nat.le_refl _,x,⟨L,R⟩,C,rfl⟩)

def pickGet (xs : List (List Int)) (i : Fin xs.length) : Pick (xs.get i) xs :=
  match xs with
  | [] => i.elim0
  | x::rs => Fin.cases (motive:=fun j => Pick ((x::rs).get j) (x::rs))
      .head (fun j => .tail (pickGet rs j)) i

def apartGet (xs : List (List Int)) (i j : Fin xs.length) (G : i<j) :
    Apart (xs.get i) (xs.get j) xs :=
  match xs with
  | [] => i.elim0
  | x::rs =>
    Fin.cases (motive:=fun k => k<j → Apart ((x::rs).get k) ((x::rs).get j) (x::rs))
      (Fin.cases (motive:=fun k => (⟨0,Nat.zero_lt_succ _⟩ : Fin (x::rs).length)<k →
        Apart ((x::rs).get ⟨0,Nat.zero_lt_succ _⟩) ((x::rs).get k) (x::rs))
        (fun H => False.elim (Nat.lt_irrefl _ H)) (fun k _ => .head (pickGet rs k)) j)
      (fun k => Fin.cases (motive:=fun j' => k.succ<j' →
          Apart ((x::rs).get k.succ) ((x::rs).get j') (x::rs))
        (fun H => False.elim (Nat.not_lt_zero _ H)) (fun j' H => .tail (apartGet rs k j' (Nat.lt_of_succ_lt_succ H))) j)
      i G

def Layer {p : Row} (B : Basis p.num) (i : Fin B.rows.length) : Row :=
  intRow (B.rows.get i)

theorem uniqueLayer {p : Row} (B : Basis p.num) {a b : Value} (AB : le a b)
    {X : Family} (i j : Fin B.rows.length)
    (I : RootAt (Layer B i) a b X) (J : RootAt (Layer B j) a b X) : i=j := by
  by_cases E : i=j
  · exact E
  · exact False.elim ((Fin.lt_or_lt_of_ne E).elim
      (fun H => bezoutDisjoint (pairAt (apartGet B.rows i j H) B.pairwise) AB I J)
      (fun H => bezoutDisjoint (pairAt (apartGet B.rows j i H) B.pairwise) AB J I))

theorem uniqueMultiplicity {p : Row} (B : Basis p.num) {a b : Value} (AB : le a b)
    {X : Family} (I : ∃ i : Fin B.rows.length, RootAt (Layer B i) a b X) :
    ∃ m : Nat, (∃ i : Fin B.rows.length, m=i.val+1 ∧ RootAt (Layer B i) a b X) ∧
      ∀ n, (∃ j : Fin B.rows.length, n=j.val+1 ∧ RootAt (Layer B j) a b X) → n=m := by
  obtain ⟨i,T⟩ := I
  exact ⟨i.val+1,⟨i,rfl,T⟩,fun n ⟨j,E,U⟩ => by rw [E,uniqueLayer B AB i j T U]⟩


def Excluded (p : Row) (a b : Value) (X : Family) : Prop :=
  ∃ k : Int, 0<k ∧ ∃ n, ∀ y, Late (namedImage p a b X) n y → Away k y

theorem awayStable {F : Family} {k : Int} (C : RelationalTail.Cauchy F) (K : 0<k) :
    ∃ n, ∀ y, Late F n y → Away k y → ∀ u, Late F n u → Away (2*k) u := by
  obtain ⟨n,N⟩ := C (2*k) (Int.mul_pos (by decide) K)
  refine ⟨n,fun y Y A u U => (zeroSep (2*k) u).mp ?_⟩
  rcases (zeroSep k y).mpr A with P|P
  · exact .inl ((RelationalTail.split P u).resolve_right (N y u Y U))
  · exact .inr ((RelationalTail.split P u).resolve_left (N u y U Y))

theorem eitherExcluded {f g : List Int} (B : Bezout f g) {a b : Value} (AB : le a b)
    {X : Family} (C : Center a b X) :
    Excluded (intRow f) a b X ∨ Excluded (intRow g) a b X := by
  let m := rowBound a b (leftCoeff B)
  let n := rowBound a b (rightCoeff B)
  have M : 0<m := row_live _ _ _
  have N : 0<n := row_live _ _ _
  have K : 0<2*m := Int.mul_pos (by decide) M
  have J : 0<2*n := Int.mul_pos (by decide) N
  obtain ⟨i,I⟩ := awayStable (BernsteinLocalMargin2140.namedCauchy (p:=intRow f) C) K
  obtain ⟨j,J'⟩ := awayStable (BernsteinLocalMargin2140.namedCauchy (p:=intRow g) C) J
  obtain ⟨x,L,R,A,D⟩ := NamedContinuity.both AB C (SignedOrderCore.positive i) (SignedOrderCore.positive j)
  have S := BezoutPairedMargin2305.dichotomy M N (BezoutPairedMargin2305.normalizedRows B x)
    (row_bound a b x (leftCoeff B) ⟨L,R⟩) (row_bound a b x (rightCoeff B) ⟨L,R⟩)
  exact S.elim
    (fun P => .inl ⟨_,Int.mul_pos (by decide) K,i,I _ ⟨i,Nat.le_refl _,x,⟨L,R⟩,A,rfl⟩ P⟩)
    (fun P => .inr ⟨_,Int.mul_pos (by decide) J,j,J' _ ⟨j,Nat.le_refl _,x,⟨L,R⟩,D,rfl⟩ P⟩)

theorem otherExcluded {p : Row} (B : Basis p.num) {a b : Value} (AB : le a b)
    {X : Family} (i j : Fin B.rows.length) (D : i≠j) (I : RootAt (Layer B i) a b X) :
    Excluded (Layer B j) a b X := by
  have no : ¬Excluded (Layer B i) a b X := by
    rintro ⟨k,K,s,S⟩
    obtain ⟨n,N⟩ := zeroTail I.2 K
    obtain ⟨w,W⟩ := BernsteinLocalMargin2140.namedSupply (p:=Layer B i) AB I.1 (n+s)
    exact N w (RelationalTail.lower_cutoff (Nat.le_add_right _ _) W)
      (S w (RelationalTail.lower_cutoff (Nat.le_add_left _ _) W))
  exact (Fin.lt_or_lt_of_ne D).elim
    (fun H => (eitherExcluded (pairAt (apartGet B.rows i j H) B.pairwise) AB I.1).resolve_left no)
    (fun H => (eitherExcluded (pairAt (apartGet B.rows j i H) B.pairwise) AB I.1).resolve_right no)


theorem finiteCandidates (n : Nat) (E : Fin n → Prop)
    (H : ∀ i j, i≠j → E i ∨ E j) :
    (∀ i,E i) ∨ ∃ i, ∀ j, j≠i → E j := by
  induction n with
  | zero => exact .inl (fun i => i.elim0)
  | succ n ih =>
    have T := ih (fun i => E i.succ) (fun i j N => H i.succ j.succ
      (fun P => N (Fin.succ_inj.mp P)))
    rcases T with All|⟨i,I⟩
    · exact .inr ⟨0,Fin.cases (fun D => False.elim (D rfl)) (fun j _ => All j)⟩
    · rcases H 0 i.succ (fun D => Nat.noConfusion (congrArg Fin.val D)) with Z|P
      · exact .inr ⟨i.succ,Fin.cases (fun _ => Z) (fun j D => I j (fun E => D (congrArg Fin.succ E)))⟩
      · refine .inr ⟨0,Fin.cases (fun D => False.elim (D rfl)) (fun j _ => ?_)⟩
        by_cases E : j=i
        · exact E.symm ▸ P
        · exact I j E

theorem candidates {p : Row} (B : Basis p.num) {a b : Value} (AB : le a b)
    {X : Family} (C : Center a b X) :
    (∀ i : Fin B.rows.length, Excluded (Layer B i) a b X) ∨
      ∃ i : Fin B.rows.length, ∀ j, j≠i → Excluded (Layer B j) a b X :=
  finiteCandidates B.rows.length (fun i=>Excluded (Layer B i) a b X) (fun i j D =>
    (Fin.lt_or_lt_of_ne D).elim
      (fun H => eitherExcluded (pairAt (apartGet B.rows i j H) B.pairwise) AB C)
      (fun H => (eitherExcluded (pairAt (apartGet B.rows j i H) B.pairwise) AB C).elim Or.inr Or.inl))

#print axioms candidates
#print axioms otherExcluded
#print axioms eitherExcluded
#print axioms bezoutDisjoint
#print axioms uniqueLayer
#print axioms uniqueMultiplicity
end CoefficientPole.LayerNamedMultiplicity2315
