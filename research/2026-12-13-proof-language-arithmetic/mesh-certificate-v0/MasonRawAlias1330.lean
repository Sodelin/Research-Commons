import MasonRawAllDegreesClean1330
import MasonGcdAlias1325
set_option autoImplicit false
namespace CoefficientPole.MasonRawAlias
open ListDegree (lastDegree last_exact coefficients)
open IntegerPseudoEuclid (combine Live)
open MasonRawAllDegreesClean (check Output read)
open MasonCertificateCheck (sameRows sameRows_exact)
open IntegerRowArithmetic (plus plus_coeff)
open ActualStockGcdAlias (Alias scan_alias gcd_alias derivative_quotient_alias)
abbrev Gate (a b c : List Int) :=
  sameRows c (plus a b) = true ∧ lastDegree (combine a b).row = some 0 ∧
    ∃ i j k : Nat, lastDegree a = some i ∧ lastDegree b = some j ∧
      lastDegree c = some k ∧ 0 < i+j

private theorem scanSome {p : List Int} {n : Nat} (h : lastDegree p=some n) :
    MasonRawEuclid.scan p=some ⟨n,(last_exact p _).mp h⟩ := by
  unfold MasonRawEuclid.scan
  split
  · rename_i e; cases e.symm.trans h
  · rename_i j e
    have eq := Option.some.inj (e.symm.trans h)
    subst j
    rfl

private theorem source_is {p : List Int} (h : Live p) {n : Nat} (d : lastDegree p = some n) :
    (StockQuotientDegree.derivativeDegrees p h).source=n :=
  Option.some.inj (((last_exact p _).mpr (StockQuotientDegree.derivativeDegrees p h).sourceExact).symm.trans d)

theorem complete {a b c : List Int} (g : Gate a b c) : ∃ o, check a b c = some o := by
  obtain ⟨eq, guard,i,j,k,di,dj,dk,p⟩ := g
  unfold check
  rw [dif_pos eq]
  dsimp only
  rw [dif_pos guard]
  rw [scanSome di]
  change ∃ o, Option.bind (MasonRawEuclid.scan b) _ = some o
  rw [scanSome dj]
  change ∃ o, Option.bind (MasonRawEuclid.scan c) _ = some o
  rw [scanSome dk]
  let ha : Live a := ⟨i,((last_exact a i).mp di).2⟩
  let hb : Live b := ⟨j,((last_exact b j).mp dj).2⟩
  have p' : 0 < (StockQuotientDegree.derivativeDegrees a ha).source +
      (StockQuotientDegree.derivativeDegrees b hb).source := by
    rw [source_is ha di, source_is hb dj]; exact p
  change ∃ o, dite (0 < (StockQuotientDegree.derivativeDegrees a ha).source +
      (StockQuotientDegree.derivativeDegrees b hb).source) _ _ = some o
  rw [dif_pos p']
  exact ⟨_,rfl⟩

theorem sound {a b c : List Int} {o : Output a b c} (h : check a b c=some o) : Gate a b c := by
  have s : sameRows c (plus a b)=true := (sameRows_exact _ _).mpr fun k=>
    (o.summed k).trans (plus_coeff a b k).symm
  have d : lastDegree (combine a b).row=some 0 := by
    unfold check at h
    rw [dif_pos s] at h
    dsimp only at h
    by_cases p : lastDegree (combine a b).row=some 0
    · exact p
    · rw [dif_neg p] at h
      cases h
  have pos : 0 < o.da.source + o.db.source := by
    apply Nat.pos_of_ne_zero
    intro z
    have a0 : o.da.source=0 := Nat.eq_zero_of_le_zero (z ▸ Nat.le_add_right _ _)
    have b0 : o.db.source=0 := Nat.eq_zero_of_le_zero (z ▸ Nat.le_add_left _ _)
    have az : ∀ k, 0 < k → coefficients a k = 0 := a0 ▸ o.da.sourceExact.1
    have bz : ∀ k, 0 < k → coefficients b k = 0 := b0 ▸ o.db.sourceExact.1
    have c0 : o.dc.source = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.le_of_not_lt fun hc=>o.dc.sourceExact.2
        ((o.summed _).trans ((congrArg₂' (fun a b : Int => a+b) (az _ hc) (bz _ hc)).trans rfl))
    have qa : o.da.quotient=0 := by
      rw [StockQuotientDegree.quotient_sub,a0,Nat.zero_sub]
    have qb : o.db.quotient=0 := by
      rw [StockQuotientDegree.quotient_sub,b0,Nat.zero_sub]
    have qc : o.dc.quotient=0 := by
      rw [StockQuotientDegree.quotient_sub,c0,Nat.zero_sub]
    have bad := o.strict.1
    change o.da.source < o.da.quotient+o.db.quotient+o.dc.quotient at bad
    rw [qa,qb,qc] at bad
    exact Nat.not_lt_zero _ bad
  exact ⟨s,d,_,_,_,(last_exact _ _).mpr o.da.sourceExact,(last_exact _ _).mpr o.db.sourceExact,
    (last_exact _ _).mpr o.dc.sourceExact,pos⟩
where
  congrArg₂' {a b c d : Int} (f : Int→Int→Int) (e : a=b) (j : c=d) : f a c=f b d :=
    e ▸ j ▸ rfl

theorem gate_alias {a b c a' b' c' : List Int}
    (A : Alias a a') (B : Alias b b') (C : Alias c c') (g : Gate a b c) : Gate a' b' c' := by
  obtain ⟨eq,guard,i,j,k,di,dj,dk,p⟩ := g
  have ea : Live a := ⟨i,((last_exact a i).mp di).2⟩
  refine ⟨(sameRows_exact _ _).mpr (fun k=>?_),
    (gcd_alias A B ea).symm.trans guard,i,j,k,
    (scan_alias A).symm.trans di,(scan_alias B).symm.trans dj,(scan_alias C).symm.trans dk,p⟩
  rw [plus_coeff,←A k,←B k,←C k,←plus_coeff]
  exact (sameRows_exact _ _).mp eq k

theorem accepts_alias {a b c a' b' c' : List Int}
    (A : Alias a a') (B : Alias b b') (C : Alias c c') :
    (∃ o, check a b c=some o) ↔ (∃ o, check a' b' c'=some o) :=
  ⟨fun ⟨o,h⟩=>complete (gate_alias A B C (sound h)),
   fun ⟨o,h⟩=>complete (gate_alias (fun k=>(A k).symm)
     (fun k=>(B k).symm) (fun k=>(C k).symm) (sound h))⟩

#print axioms complete
#print axioms sound
#print axioms gate_alias
#print axioms accepts_alias
end CoefficientPole.MasonRawAlias
