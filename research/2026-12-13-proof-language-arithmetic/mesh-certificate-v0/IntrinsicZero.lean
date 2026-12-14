import IntrinsicGauge
set_option autoImplicit false
namespace IntrinsicZero
open IntrinsicGauge
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same delta)
open MovingWindow (atom)
open RelationalTail (Sep)
variable {x y z a b p : Value} {A : Gauge} {D : Assignment} {k : Int}

private theorem trans (h : le x y) (g : le y z) : le x z := by
  have f := scale z.pos h
  have q := scale x.pos g
  apply unscale y.pos
  simp only [slide,switch,timesComm] at f q ⊢
  exact tri f q

private theorem strict (h : lt x y) (g : le y z) : lt x z := by
  have f := ltScale z.pos h
  have q := scale x.pos g
  apply ltUnscale y.pos
  simp only [slide,switch,timesComm] at f q ⊢
  exact tri f q

private theorem eqle (h : Same x y) : le x y := by
  unfold le
  rw [show x.v*y.d=y.v*x.d from h]
  exact refl _

theorem monotone {l u : Value} (s : Sum A a b k x y l u) : le x y := by
  induction s with
  | leaf _ xy => exact xy
  | join _ _ g q => exact trans g q

theorem zero_sum {l u : Value} (s : Sum A a b k x y l u) (e : Same x y) :
    l.v = 0 ∧ u.v = 0 := by
  induction s with
  | @leaf x y L U p q l u _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h : delta y x = 0 := by
      unfold delta
      rw [show x.v*y.d=y.v*x.d from e,diag]
    constructor <;> simp only [area,h,zeroTimes]
  | @join x m y l u i o left right h g =>
    have f : Same x m := anti (monotone left) (trans (monotone right) (eqle e.symm))
    have j : Same m y := anti (monotone right) (trans (eqle e.symm) (monotone left))
    have lz := h f
    have rz := g j
    constructor <;> simp only [EndpointMotion.add,AdjacentSplice.plus,lz.1,lz.2,rz.1,rz.2,zeroTimes,Int.zero_add]

private theorem strict_right (h : le x y) (g : lt y z) : lt x z := by
  have f := scale z.pos h
  have q := ltScale x.pos g
  apply ltUnscale y.pos
  simp only [slide,switch,timesComm] at f q ⊢
  exact weakStrict f q

theorem admitted (e : Same a b) (f : Cover D a b A) (hk : 0<k) :
    ∃ l u, Sum A a b k a b l u := by
  obtain ⟨L,U,c,lo,hi⟩ := PointCoherence.rational a
  have hc : ∀ t, lt b t → U t := fun t h => (hi t).mpr (strict_right (eqle e) h)
  obtain ⟨p,q,l,u,w,lw,uw,_⟩ := f.1 L U c (fun t v => (lo t).mpr v) hc
  refine ⟨_,_,Sum.leaf (refl _) (eqle e) (refl _) ?_ c (fun t v => (lo t).mpr v)
    hc w ((lo p).mp lw) (strict_right (eqle e.symm) ((hi q).mp uw)) ?_ ?_⟩
  · intro bad
    exact noLt (eqle e.symm) (RelationalTail.pos hk bad)
  · exact fun z => noLt (refl _) ((hi a).mp z)
  · exact fun z => noLt (eqle e) ((lo b).mp z)

private theorem to_zero {q : Value} (h : q.v=0) : Same q (atom 0) := by
  change q.v*1=0*q.d
  rw [h,zeroTimes,zeroTimes]

theorem exact_zero (e : Same a b) (f : Cover D a b A) :
    (Low D a b p ↔ lt p (atom 0)) ∧ (High D a b p ↔ lt (atom 0) p) := by
  constructor
  · constructor
    · rintro ⟨r,pr,B,k,hk,g,test⟩
      obtain ⟨l,u,s⟩ := admitted e g hk
      have z := to_zero (zero_sum s e).1
      exact strict pr (trans (test l u s) (eqle z))
    · intro h
      exact ⟨atom 0,h,A,1,positive 0,f,fun l u s => eqle (to_zero (zero_sum s e).1).symm⟩
  · constructor
    · rintro ⟨r,rp,B,k,hk,g,test⟩
      obtain ⟨l,u,s⟩ := admitted e g hk
      have z := to_zero (zero_sum s e).2
      have step (e : le (atom 0) r) : lt (atom 0) p := by
        have f := scale p.pos e
        have q := ltScale (atom 0).pos rp
        apply ltUnscale r.pos
        simp only [slide,switch,timesComm] at f q ⊢
        exact weakStrict f q
      exact step (trans (eqle z.symm) (test l u s))
    · intro h
      exact ⟨atom 0,h,A,1,positive 0,f,fun l u s => eqle (to_zero (zero_sum s e).2)⟩

#print axioms monotone
#print axioms zero_sum
#print axioms admitted
#print axioms exact_zero
end IntrinsicZero
