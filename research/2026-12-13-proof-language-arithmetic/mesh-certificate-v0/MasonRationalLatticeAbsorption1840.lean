import MasonRationalGcdAlias1835
set_option autoImplicit false
namespace CoefficientPole.MasonRationalLatticeAbsorption
open MasonGeneralRationalABC (Row)
open MasonGeneralRationalAlias (RowSame)
open MasonLiteralRationalLcm (QDiv toStocked fromStocked)
open MasonTotalRationalLcm (zeroRow trans)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients lastDegree last_spec last_exact)

abbrev G := MasonRationalGcdFold.pair
abbrev L := MasonTotalRationalLcm.compute

def self (p : Row) : QDiv p p := fromStocked (StockEuclideanTransfer.self p.num)

structure Same (p q : Row) where
  forward : QDiv p q
  backward : QDiv q p

def Same.chain {p q r : Row} (A : Same p q) (B : Same q r) : Same p r :=
  ⟨trans A.forward B.forward,trans B.backward A.backward⟩

def recode {p q : Row} (E : RowSame p q) : Same p q :=
  ⟨MasonRationalGcdAlias.aliasTarget E (self p),
    MasonRationalGcdAlias.aliasTarget (MasonRationalFoldAlias.reverse E) (self q)⟩

def meetCongr {p q r s : Row} (A : Same p r) (B : Same q s) :
    Same (G p q).row (G r s).row :=
  ⟨(G r s).greatest (trans (G p q).left A.forward) (trans (G p q).right B.forward),
   (G p q).greatest (trans (G r s).left A.backward) (trans (G r s).right B.backward)⟩

def joinCongr {p q r s : Row} (A : Same p r) (B : Same q s) :
    Same (L p q).row (L r s).row :=
  ⟨(L p q).least (trans A.forward (L r s).left) (trans B.forward (L r s).right),
   (L r s).least (trans A.backward (L p q).left) (trans B.backward (L p q).right)⟩

def meetAbsorb (p q : Row) : Same (G p (L p q).row).row p :=
  ⟨(G p (L p q).row).left,(G p (L p q).row).greatest (self p) (L p q).left⟩

def joinAbsorb (p q : Row) : Same (L p (G p q).row).row p :=
  ⟨(L p (G p q).row).least (self p) (G p q).left,(L p (G p q).row).left⟩

abbrev Normal (p : Row) := p=zeroRow ∨
  ∃ k,lastDegree p.num=some k ∧ coefficients p.num k=p.den ∧ 0<p.den

private theorem zero_of {p : List Int} (H : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have E := last_spec p
  rw [H] at E
  exact E

private theorem live_of_normal {p : Row} (H : Live p.num) (N : Normal p) :
    ∃ k,lastDegree p.num=some k ∧ coefficients p.num k=p.den ∧ 0<p.den := by
  cases N with
  | inr M => exact M
  | inl Z =>
    rw [Z] at H
    obtain ⟨k,F⟩ := H
    exact False.elim (F rfl)

theorem normalized_unique {p q : Row} (P : Normal p) (Q : Normal q) (E : Same p q) :
    RowSame p q := by
  cases h : lastDegree p.num with
  | none =>
    have a := zero_of h
    have b := MasonStockLcm.zeroImage a (toStocked E.forward)
    intro k
    rw [a k,b k,Int.mul_zero,Int.mul_zero]
  | some i =>
    cases j : lastDegree q.num with
    | none =>
      have b := zero_of j
      have a := MasonStockLcm.zeroImage b (toStocked E.backward)
      intro k
      rw [a k,b k,Int.mul_zero,Int.mul_zero]
    | some k =>
      have PH : Live p.num := ⟨i,((last_exact _ _).mp h).2⟩
      have QH : Live q.num := ⟨k,((last_exact _ _).mp j).2⟩
      obtain ⟨i',X,Aeq,_⟩ := live_of_normal PH P
      obtain ⟨k',Y,Beq,_⟩ := live_of_normal QH Q
      have M := MasonActualCanonicalLcm.sameStock (toStocked E.forward) (toStocked E.backward) PH QH
      intro l
      exact ((congrArg (fun z=>z*coefficients p.num l) Beq).symm.trans
        ((MasonRawRationalLcm.monicCross M ((last_exact _ _).mp X) ((last_exact _ _).mp Y) l).trans
        (congrArg (fun z=>z*coefficients q.num l) Aeq)))

theorem join_normal (p q : Row) : Normal (L p q).row := by
  cases P : lastDegree p.num with
  | none => exact .inl (MasonTotalRationalLcm.zeroLeft p q P)
  | some k =>
    cases Q : lastDegree q.num with
    | none => exact .inl (MasonTotalRationalLcm.zeroRight p q Q)
    | some j => exact .inr (MasonTotalRationalLcm.monic_if_live p q
      ⟨k,((last_exact _ _).mp P).2⟩ ⟨j,((last_exact _ _).mp Q).2⟩)

def norm (p : Row) : Row := (G p p).row

def normSame (p : Row) : Same p (norm p) :=
  ⟨(G p p).greatest (self p) (self p),(G p p).left⟩

theorem meet_absorption {p p' q : Row} (A : Same p p') :
    RowSame (G p (L p q).row).row (norm p') :=
  normalized_unique (MasonRationalGcdFold.monicOrZero ..) (MasonRationalGcdFold.monicOrZero ..)
    ((meetAbsorb p q).chain (A.chain (normSame p')))

theorem join_absorption {p p' q : Row} (A : Same p p') :
    RowSame (L p (G p q).row).row (norm p') :=
  normalized_unique (join_normal ..) (MasonRationalGcdFold.monicOrZero ..)
    ((joinAbsorb p q).chain (A.chain (normSame p')))

#print axioms normalized_unique
#print axioms meet_absorption
#print axioms join_absorption
end CoefficientPole.MasonRationalLatticeAbsorption
