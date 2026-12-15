import VisibleConservative
set_option autoImplicit false
namespace OptionalLayers
open ModulusZone (Value)
open RationalDensity (Graph)
open RelationalTail (Supply Cauchy Late)
open MovingWindow (atom)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open EndpointMotion (add)
open ConservativeTags (translate)
open VisibleConservative (support visible)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
variable {G D E J K : Graph} {a b : Value}

theorem support_translate (zero : ∀ t,D t (atom 0)) (t : Value) :
    support (translate G D) t ↔ support G t := by
  constructor
  · rintro ⟨v,w,u,g,d,e⟩
    exact ⟨w,g⟩
  rintro ⟨v,g⟩
  exact ⟨_,v,atom 0,g,zero t,rfl⟩

theorem same_visible (zero : ∀ t,D t (atom 0)) (t v : Value) :
    visible (translate G D) E t v ↔ visible G E t v :=
  or_congr Iff.rfl (and_congr Iff.rfl (support_translate zero t))


private theorem map_sum (f : ∀ t u, G t u → J t u) {k : Int} {x y v : Value}
    (p : Sum G k x y v) : Sum J k x y v := by
  induction p with
  | leaf h e l r g => exact .leaf h e l r (f _ _ g)
  | join _ _ p q => exact .join p q

private theorem map_late (f : ∀ t u, G t u → J t u) {n : Nat} {v : Value}
    (p : Late (ordinary G a b) n v) : Late (ordinary J a b) n v := by
  obtain ⟨i,hi,h⟩ := p
  exact ⟨i,hi,map_sum f h⟩

theorem visible_cauchy (zero : ∀ t,D t (atom 0)) :
    Cauchy (ordinary (visible (translate G D) E) a b) ↔ Cauchy (ordinary (visible G E) a b) := by
  constructor <;> intro h j hj <;> obtain ⟨i,p⟩ := h j hj <;> refine ⟨i,?_⟩
  · exact fun x y hx hy => p x y
      (map_late (fun t w=>(same_visible zero t w).mpr) hx)
      (map_late (fun t w=>(same_visible zero t w).mpr) hy)
  exact fun x y hx hy => p x y
    (map_late (fun t w=>(same_visible zero t w).mp) hx)
    (map_late (fun t w=>(same_visible zero t w).mp) hy)

private theorem incl (zero : ∀ t,D t (atom 0)) (t v : Value) (g : G t v) : translate G D t v := by
  refine ⟨v,atom 0,g,zero t,?_⟩
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  have one (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [zeroTimes,Int.add_zero,one,one]

private theorem supplied (s : Supply (ordinary G a b)) (f : ∀ t v, G t v → J t v) :
    Supply (ordinary J a b) := fun n=>let ⟨v,e⟩ := s n;⟨v,map_late f e⟩

private theorem integral_sub (s : Supply (ordinary G a b)) (f : ∀ t v, G t v → J t v)
    (j : Integrates J a b) : Integrates G a b := by
  have h := MixedCriterion.law j.2
  refine ⟨s,CleanCut.cut s ?_⟩
  intro k hk
  obtain ⟨i,p⟩ := h k hk
  exact ⟨i,fun x y hx hy=>p x y (map_late f hx) (map_late f hy)⟩

theorem two (g : Integrates G a b) (d0 : ∀ t,D t (atom 0)) (e0 : ∀ t,E t (atom 0)) :
    Integrates (translate (translate G D) E) a b ↔
      Cauchy (ordinary (visible G D) a b) ∧ Cauchy (ordinary (visible G E) a b) := by
  constructor
  · intro h
    have q := integral_sub (supplied g.1 (incl d0)) (incl e0) h
    exact ⟨(VisibleConservative.exact d0 g).mp q,
      (visible_cauchy d0).mp ((VisibleConservative.exact e0 q).mp h)⟩
  rintro ⟨d,e⟩
  have q := (VisibleConservative.exact d0 g).mpr d
  exact (VisibleConservative.exact e0 q).mpr ((visible_cauchy d0).mpr e)

theorem two_conservation (g : Integrates G a b) (d0 : ∀ t,D t (atom 0)) (e0 : ∀ t,E t (atom 0))
    (h : Integrates (translate (translate G D) E) a b) :
    SameTests G (translate (translate G D) E) a b := by
  have q := integral_sub (supplied g.1 (incl d0)) (incl e0) h
  intro p
  have x := VisibleConservative.conservation d0 g q p
  have y := VisibleConservative.conservation e0 q h p
  exact ⟨x.1.trans y.1,x.2.trans y.2⟩

structure Layer where
  defect : Graph
  zero : ∀ t,defect t (atom 0)

def applyAll (G : Graph) : List Layer → Graph
  | [] => G
  | d::ds => applyAll (translate G d.defect) ds

def Good (G : Graph) (a b : Value) : List Layer → Prop
  | [] => True
  | d::ds => Cauchy (ordinary (visible G d.defect) a b) ∧ Good G a b ds

theorem base_in_all (ds : List Layer) : ∀ G : Graph, ∀ x v, G x v → applyAll G ds x v := by
  induction ds with
  | nil => exact fun _ _ _ e=>e
  | cons d ds ih => exact fun G x v e=>ih (translate G d.defect) x v (incl d.zero x v e)

theorem good_fixed (ds : List Layer) (zero : ∀ t,D t (atom 0)) :
    Good (translate G D) a b ds ↔ Good G a b ds := by
  induction ds with
  | nil => exact Iff.rfl
  | cons d ds ih => exact and_congr (visible_cauchy zero) ih

theorem finite (ds : List Layer) (g : Integrates G a b) :
    Integrates (applyAll G ds) a b ↔ Good G a b ds := by
  induction ds generalizing G with
  | nil => exact ⟨fun _=>True.intro,fun _=>g⟩
  | cons d ds ih =>
    constructor
    · intro h
      have t := integral_sub (supplied g.1 (incl d.zero)) (base_in_all ds (translate G d.defect)) h
      exact ⟨(VisibleConservative.exact d.zero g).mp t,(good_fixed ds d.zero).mp ((ih t).mp h)⟩
    rintro ⟨q,s⟩
    have t := (VisibleConservative.exact d.zero g).mpr q
    exact (ih t).mpr ((good_fixed ds d.zero).mpr s)

theorem finite_conservation (ds : List Layer) (g : Integrates G a b)
    (h : Integrates (applyAll G ds) a b) : SameTests G (applyAll G ds) a b := by
  induction ds generalizing G with
  | nil => exact fun _=>⟨Iff.rfl,Iff.rfl⟩
  | cons d ds ih =>
    have t := integral_sub (supplied g.1 (incl d.zero)) (base_in_all ds (translate G d.defect)) h
    intro p
    have x := VisibleConservative.conservation d.zero g t p
    have y := ih t h p
    exact ⟨x.1.trans y.1,x.2.trans y.2⟩

#print axioms support_translate
#print axioms same_visible
#print axioms visible_cauchy
#print axioms two
#print axioms two_conservation
#print axioms finite
#print axioms finite_conservation

theorem good_iff_member (ds : List Layer) :
    Good G a b ds ↔ ∀ d, d ∈ ds → Cauchy (ordinary (visible G d.defect) a b) := by
  induction ds with
  | nil => exact ⟨(fun _ _ h=>nomatch h),fun _=>True.intro⟩
  | cons d ds ih =>
    constructor
    · rintro ⟨h,g⟩ x m
      cases m with
      | head _ => exact h
      | tail _ q => exact ih.mp g x q
    intro h
    exact ⟨h d (.head _),ih.mpr (fun x p=>h x (.tail _ p))⟩

/-- Integrability depends only on the individual layers occurring, not their
    order or repetition. This is about the integral, not equality of graphs. -/
theorem roster_invariant (ds es : List Layer) (g : Integrates G a b)
    (adm : ∀ d, d ∈ ds ↔ d ∈ es) :
    Integrates (applyAll G ds) a b ↔ Integrates (applyAll G es) a b := by
  refine (finite ds g).trans ((good_iff_member ds).trans (Iff.trans ?_ ((good_iff_member es).symm.trans (finite es g).symm)))
  exact ⟨fun p d h=>p d ((adm d).mpr h),fun p d h=>p d ((adm d).mp h)⟩

#print axioms good_iff_member
#print axioms roster_invariant
end OptionalLayers
