import NonnegativePolynomialChart1730
set_option autoImplicit false
namespace PolynomialChartScan
open ModulusZone (Value)
open PolynomialWidth (Term eval deriv Pull)
open NonnegativePolynomialChart (z o Active Nonnegative InverseRank Inv)
open SignedOrderCore
open CofinalChart (inverse_inside)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open RationalDensity (Graph)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)

def first : List Term → Option Term
| [] => none
| p::ps => if 0<p.coeff.v then some p else first ps

theorem hits {l : List Term} {p : Term} (h : first l=some p) : p ∈ l ∧ 0<p.coeff.v := by
  induction l with
  | nil => cases h
  | cons q qs ih =>
    unfold first at h
    by_cases e : 0<q.coeff.v
    · rw [if_pos e] at h
      cases h
      exact ⟨.head qs,e⟩
    rw [if_neg e] at h
    have ⟨m,p⟩ := ih h
    exact ⟨.tail q m,p⟩

theorem miss {l : List Term} : first l=none ↔ ∀ p, p ∈ l → ¬0<p.coeff.v := by
  induction l with
  | nil =>
    constructor
    · intro _ _ h
      cases h
    · intro _
      rfl
  | cons p ps ih =>
    constructor
    · intro h q m
      unfold first at h
      by_cases e : 0<p.coeff.v
      · rw [if_pos e] at h
        cases h
      rw [if_neg e] at h
      cases m with
      | head => exact e
      | tail _ m => exact ih.mp h q m
    · intro h
      unfold first
      rw [if_neg (h p (.head ps))]
      exact ih.mpr (fun q m=>h q (.tail p m))

def compile (A : Value) (l : List Term) (j : Int) : Option Int :=
  if 0<A.v then some (j*A.d)
  else match first l with
    | none=>none
    | some p=>some (j^(p.offset+2)*p.coeff.d)

theorem accepted {A : Value} {l : List Term} {j k : Int} (h : compile A l j=some k) :
    InverseRank A l j k := by
  unfold compile at h
  by_cases e : 0<A.v
  · rw [if_pos e] at h
    cases h
    exact .inl ⟨e,rfl⟩
  rw [if_neg e] at h
  cases q : first l with
  | none => rw [q] at h; cases h
  | some p =>
    rw [q] at h
    cases h
    obtain ⟨m,h⟩ := hits q
    exact .inr ⟨p,m,h,rfl⟩

theorem reject {A : Value} {l : List Term} {j : Int} :
    compile A l j=none ↔ ¬Active A l := by
  unfold compile
  by_cases e : 0<A.v
  · rw [if_pos e]
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim (h (.inl e))
  rw [if_neg e]
  cases q : first l with
  | none =>
    exact ⟨fun _ h=>by
      rcases h with m|⟨p,m,h⟩
      · exact e m
      exact miss.mp q p m h,fun _=>rfl⟩
  | some p =>
    obtain ⟨m,h⟩ := hits q
    constructor
    · intro h
      cases h
    · intro r
      exact False.elim (r (.inr ⟨p,m,h⟩))
  
theorem checked (C A : Value) (l : List Term) (a : 0≤A.v) (b : Nonnegative l)
    {j k : Int} (hj : 0<j) (r : compile A l j=some k) : 0<k ∧ Inv (eval C A l) j k :=
  NonnegativePolynomialChart.rank_correct C A l a b hj (accepted r)

theorem rooted (C A : Value) (l : List Term) (a : 0≤A.v) (b : Nonnegative l) (h : Active A l)
    {G : Graph} (g : Integrates G (eval C A l z) (eval C A l o))
    (d : PolynomialChartSubstitution.PreimageDense (eval C A l) G z o) {U V : Point}
    (u : Inside (eval C A l z) (eval C A l o) U) (v : Inside (eval C A l z) (eval C A l o) V) :
    let c := NonnegativePolynomialChart.chart C A l a b h
    Agree (intrinsic (Pull (eval C A l) (deriv A l) G) (inverse_inside c u) (inverse_inside c v))
      (intrinsic G u v) := by
  have p : PowerIntegral.Enclosed z o := ⟨refl _,show (0:Int)<1 from positive 0,refl _⟩
  exact PolynomialChartSubstitution.rooted C A l p (NonnegativePolynomialChart.chart C A l a b h) g d u v

#print axioms hits
#print axioms miss
#print axioms accepted
#print axioms reject
#print axioms checked
#print axioms rooted
end PolynomialChartScan

