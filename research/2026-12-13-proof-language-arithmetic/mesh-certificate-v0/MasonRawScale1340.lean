import MasonRawAlias1330
import MasonStockScale1335
set_option autoImplicit false
namespace CoefficientPole.MasonRawScale
open ListDegree (coefficients lastDegree last_exact)
open IntegerPseudoEuclid (Live combine)
open IntegerRowArithmetic (plus_coeff)
open ActualStockScale (Scaled gcd_scaled quotient_scaled)
open MasonRawAlias (Gate sound complete)
open MasonRawAllDegreesClean (check Output)
open MasonCertificateCheck (sameRows sameRows_exact)
open IntegerVanishing (product_nonzero)

abbrev Sum (a b c : List Int) := ∀ k, coefficients c k=coefficients a k+coefficients b k

private theorem degree_scaled {p q : List Int} {s : Int} {n : Nat} (nz : s≠0) (e : Scaled s p q)
    (h : lastDegree p = some n) : lastDegree q = some n := by
  have d := (last_exact p n).mp h
  apply (last_exact q n).mpr
  exact ⟨fun k j=>(e k).trans ((congrArg (fun x=>s*x) (d.1 k j)).trans (Int.mul_zero _)),
    fun z=>product_nonzero nz d.2 ((e n).symm.trans z)⟩

private theorem sourceTo {s : Int} {p q : List Int} (_nz : s≠0) (a : Scaled s p q) (hq : Live q) :
    Live p := by
  obtain ⟨k,h⟩ := hq
  exact ⟨k,fun z=>h ((a k).trans ((congrArg (fun u=>s*u) z).trans (Int.mul_zero _)))⟩

theorem gate_scaled {a b c a' b' c' : List Int} {s t u : Int}
    (ns : s≠0) (nt : t≠0) (nu : u≠0)
    (A : Scaled s a a') (B : Scaled t b b') (C : Scaled u c c')
    (orig : Sum a b c) (scaled : Sum a' b' c') :
    Gate a b c ↔ Gate a' b' c' := by
  constructor
  · intro g
    obtain ⟨_,guard,i,j,k,di,dj,dk,p⟩ := g
    exact ⟨(sameRows_exact _ _).mpr (fun k=>(scaled k).trans (plus_coeff _ _ _).symm),
      (gcd_scaled ns nt A B ⟨i,((last_exact a _).mp di).2⟩).symm.trans guard,
      i,j,k,degree_scaled ns A di,degree_scaled nt B dj,degree_scaled nu C dk,p⟩
  · intro g
    obtain ⟨_,guard,i,j,k,di,dj,dk,p⟩ := g
    have ha := sourceTo ns A ⟨i,((last_exact a' _).mp di).2⟩
    refine ⟨(sameRows_exact _ _).mpr (fun k=>(orig k).trans (plus_coeff _ _ _).symm),
      (gcd_scaled ns nt A B ha).trans guard,i,j,k,?_,?_,?_,p⟩
    · exact unscaleDegree ns A di
    · exact unscaleDegree nt B dj
    · exact unscaleDegree nu C dk
where
  unscaleDegree {p q : List Int} {s : Int} {n : Nat} (nz : s≠0) (e : Scaled s p q)
      (h : lastDegree q = some n) : lastDegree p = some n := by
    have d := (last_exact q n).mp h
    apply (last_exact p n).mpr
    exact ⟨fun k j=>(IntegerVanishing.nonzero_factor nz).mp
      ((PairArithmetic.timesComm _ _).trans ((e k).symm.trans (d.1 k j))),
      fun z=>d.2 ((e n).trans ((congrArg (fun x=>s*x) z).trans (Int.mul_zero _)))⟩

private theorem scaledReads {p q : List Int} {s : Int} (nz : s≠0) (e : Scaled s p q)
    (P : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon p).original)
    (Q : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon q).original) :
    P.source=Q.source ∧ P.quotient=Q.quotient := by
  have hp : Live p := ⟨P.source,P.sourceExact.2⟩
  have hq : Live q := ⟨Q.source,Q.sourceExact.2⟩
  let X := StockQuotientDegree.derivativeDegrees p hp
  let Y := StockQuotientDegree.derivativeDegrees q hq
  have sameReport (a : List Int) (U V : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon a).original) :
      StockQuotientDegree.readings U = StockQuotientDegree.readings V := by
    have es := Option.some.inj (((last_exact _ _).mpr U.sourceExact).symm.trans ((last_exact _ _).mpr V.sourceExact))
    have ed := Option.some.inj (((last_exact _ _).mpr U.divisorExact).symm.trans ((last_exact _ _).mpr V.divisorExact))
    have eq := Option.some.inj (((last_exact _ _).mpr U.quotientExact).symm.trans ((last_exact _ _).mpr V.quotientExact))
    unfold StockQuotientDegree.readings
    rw [es,ed,eq]
  have x := (sameReport _ P X).trans ((quotient_scaled nz e hp hq).trans (sameReport _ Y Q))
  exact ⟨congrArg Prod.fst x,congrArg (fun y : Nat×Nat×Nat=>y.2.2) x⟩

theorem read_scaled {a b c a' b' c' : List Int} {s t u : Int}
    (ns : s≠0) (nt : t≠0) (nu : u≠0) (A : Scaled s a a') (B : Scaled t b b') (C : Scaled u c c')
    (o : Output a b c) (o' : Output a' b' c') :
    MasonRawAllDegreesClean.read o = MasonRawAllDegreesClean.read o' := by
  have i := scaledReads ns A o.da o'.da
  have j := scaledReads nt B o.db o'.db
  have k := scaledReads nu C o.dc o'.dc
  unfold MasonRawAllDegreesClean.read
  rw [i.1,i.2,j.1,j.2,k.1,k.2]

theorem report_scaled {a b c a' b' c' : List Int} {s t u : Int}
    (ns : s≠0) (nt : t≠0) (nu : u≠0) (A : Scaled s a a') (B : Scaled t b b') (C : Scaled u c c')
    (orig : Sum a b c) (scaled : Sum a' b' c') :
    (check a b c).map MasonRawAllDegreesClean.read = (check a' b' c').map MasonRawAllDegreesClean.read := by
  have g := gate_scaled ns nt nu A B C orig scaled
  cases e : check a b c with
  | none =>
    cases f : check a' b' c' with
    | none => rfl
    | some z =>
      obtain ⟨r,h⟩ := complete (g.mpr (sound f))
      cases e.symm.trans h
  | some r =>
    cases f : check a' b' c' with
    | none =>
      obtain ⟨z,h⟩ := complete (g.mp (sound e))
      cases f.symm.trans h
    | some z => exact congrArg some (read_scaled ns nt nu A B C r z)

theorem shared_sum {a b c a' b' c' : List Int} {s : Int}
    (A : Scaled s a a') (B : Scaled s b b') (C : Scaled s c c') (h : Sum a b c) :
    Sum a' b' c' := by
  intro k
  rw [A,B,C,h,PairArithmetic.distribute]

#print axioms shared_sum
#print axioms gate_scaled
#print axioms read_scaled
#print axioms report_scaled
end CoefficientPole.MasonRawScale
