import LocalBoundTailRepair
set_option autoImplicit false
namespace TwoEndpointRepair
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le area)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply Cauchy Late)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open OrientedCut (neg)
open MovingWindow (Near)
open FreeSeam (Local)
open NamedGraph (Agree)
variable {a b x y : Value} {G H : Graph}

def flip (G : Graph) : Graph := fun t v=>G (neg t) v

theorem order_flip : le (neg y) (neg x) ↔ le x y := by
  change (-y.v)*x.d≤(-x.v)*y.d ↔ _
  rw [timesComm (-y.v),timesComm (-x.v),timesNeg,timesNeg,timesComm x.d y.v,timesComm y.d x.v]
  exact ⟨fun h=>by have q:=negOrder h;rw [Int.neg_neg,Int.neg_neg] at q;exact q,negOrder⟩

theorem strict_flip : lt (neg y) (neg x) ↔ lt x y := by
  constructor
  · intro h
    apply (fun q=>weakStrict (refl _) q)
    have e (l r : Int) (s : -r< -l) : l<r := by
      by_cases p : l<r
      · exact p
      · have q := negOrder (order p)
        exact False.elim (noLt q s)
    apply e
    change (-y.v)*x.d<(-x.v)*y.d at h
    rw [timesComm (-y.v),timesComm (-x.v),timesNeg,timesNeg,timesComm x.d y.v,timesComm y.d x.v] at h
    exact h
  · intro h
    change (-y.v)*x.d<(-x.v)*y.d
    rw [timesComm (-y.v),timesComm (-x.v),timesNeg,timesNeg,timesComm x.d y.v,timesComm y.d x.v]
    by_cases p : -(y.v*x.d)< -(x.v*y.d)
    · exact p
    · have q := negOrder (order p)
      rw [Int.neg_neg,Int.neg_neg] at q
      exact False.elim (noLt q h)

private theorem area_flip (x y v : Value) : area (neg y) (neg x) v=area x y v := by
  have ext {u w : Value} (p : u.v=w.v) (q : u.d=w.d) : u=w := by
    cases u;cases w;dsimp only at p q;cases p;cases q;rfl
  apply ext
  · change ((-x.v)*y.d-(-y.v)*x.d)*v.v=(y.v*x.d-x.v*y.d)*v.v
    rw [timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,timesComm y.d x.v,timesComm x.d y.v,
      Int.sub_eq_add_neg,Int.neg_neg,comm (-(x.v*y.d))]
    rfl
  · change x.d*y.d*v.d=y.d*x.d*v.d
    rw [timesComm x.d y.d]

theorem sum_flip {k : Int} {v : Value} (s : Sum G k x y v) :
    Sum (flip G) k (neg y) (neg x) v := by
  induction s with
  | @leaf x y t v xy fine xt ty tag =>
    rw [←area_flip]
    exact .leaf (t:=neg t) (strict_flip.mpr xy) (fun e=>fine (OrientedCut.reflected.mp e))
      (order_flip.mpr ty) (order_flip.mpr xt) (by unfold flip;rw [OrientedCut.involution];exact tag)
  | join _ _ l r =>
    rw [Spike.Stack.symV]
    exact .join r l

theorem late_flip {n : Nat} {v : Value} :
    Late (ordinary G x y) n v ↔ Late (ordinary (flip G) (neg y) (neg x)) n v := by
  constructor
  · rintro ⟨i,n,s⟩
    exact ⟨i,n,sum_flip s⟩
  · rintro ⟨i,n,s⟩
    have t := sum_flip s
    rw [OrientedCut.involution,OrientedCut.involution] at t
    exact ⟨i,n,OrdinaryDirectedUnion.lift (fun t w h=>by unfold flip at h;rw [OrientedCut.involution] at h;exact h) t⟩

theorem flip_cauchy : Cauchy (ordinary G x y) ↔ Cauchy (ordinary (flip G) (neg y) (neg x)) := by
  constructor
  · intro c j hj
    obtain ⟨n,h⟩ := c j hj
    exact ⟨n,fun _ _ p q=>h _ _ (late_flip.mpr p) (late_flip.mpr q)⟩
  · intro c j hj
    obtain ⟨n,h⟩ := c j hj
    exact ⟨n,fun _ _ p q=>h _ _ (late_flip.mp p) (late_flip.mp q)⟩

theorem flip_integrates (h : Integrates G x y) : Integrates (flip G) (neg y) (neg x) := by
  have s : Supply (ordinary (flip G) (neg y) (neg x)) := fun n=>let ⟨v,p⟩ := h.1 n; ⟨v,late_flip.mp p⟩
  exact ⟨s,CleanCut.cut s (flip_cauchy.mp (MixedCriterion.law h.2))⟩

def LeftBound (H : Graph) (a b : Value) :=
  ∃ l u : Value, ∃ m : Int, 0<m ∧ Local H a a b l u m

theorem left_flip (h : LeftBound H a b) : LocalBoundTailRepair.BoundedNear (flip H) (neg b) (neg a) := by
  obtain ⟨l,u,m,hm,f⟩ := h
  refine ⟨l,u,m,hm,?_⟩
  intro t v bt ta ht e
  have p : le a (neg t) := by
    have q := order_flip.mp (show le (neg (neg t)) (neg a) from (OrientedCut.involution t).symm ▸ ta)
    exact q
  have q : le (neg t) b := by
    exact order_flip.mp (show le (neg b) (neg (neg t)) from (OrientedCut.involution t).symm ▸ bt)
  have r : Near m a (neg t) := by
    have z := OrientedCut.involution t
    exact ⟨fun e'=>e.2 (z ▸ OrientedCut.reflected.mpr e'),
      fun e'=>e.1 (z ▸ OrientedCut.reflected.mpr e')⟩
  exact f _ _ p q ht r

def Interior (G H : Graph) (a b : Value) :=
  ∀ x y, lt a x → lt x y → lt y b → Agree (ordinary G x y) (ordinary H x y)

theorem inner_integrates (g : Integrates G a b) (s : Supply (ordinary H a b))
    (e : Interior G H a b) (ax : lt a x) (xy : lt x y) (yb : lt y b) : Integrates H x y := by
  have i := (IntrinsicNamedAddition.restrict g (weak ax) xy (weak yb)).1
  have p := e x y ax xy yb
  have hs := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior (OrdinaryTag.supply.mp s).2
    (weak ax) xy (weak yb) (fun _ _ _ _ h=>h)⟩
  exact ⟨hs,CleanCut.cut hs (NamedGraph.trans i.1 ⟨p.2,p.1⟩ p).1⟩

theorem repair_left (g : Integrates G a b) (s : Supply (ordinary H a b))
    (e : Interior G H a b) (l : LeftBound H a b)
    {c : Value} (ac : lt a c) (cb : lt c b) : Integrates H a c := by
  have sl : Supply (ordinary H a c) := OrdinaryTag.supply.mpr
    ⟨ac,FreeReflection.interior (OrdinaryTag.supply.mp s).2 (refl _) ac (weak cb) (fun _ _ _ _ h=>h)⟩
  have q : LeftBound H a c := by
    obtain ⟨l,u,m,hm,f⟩ := l
    exact ⟨l,u,m,hm,fun t v at' tc ht e=>f t v at' (Spike.Stack.transV tc (weak cb)) ht e⟩
  have cf : DensePrefixTailRepair.Cofinal (flip H) (neg c) (neg a) := by
    intro z cz za
    obtain ⟨t,zt,ta⟩ := CutHost.dense (CutHost.embed.mpr za)
    have tz := CutHost.embed.mp zt
    have aa := CutHost.embed.mp ta
    have l₁ : lt a (neg t) := strict_flip.mp (show lt (neg (neg t)) (neg a) from (OrientedCut.involution t).symm ▸ aa)
    have l₂ : lt (neg t) c := strict_flip.mp
      (show lt (neg c) (neg (neg t)) from (OrientedCut.involution t).symm ▸ TubePatch.smaller cz (weak tz))
    have it := flip_integrates (inner_integrates g s e l₁ l₂ cb)
    rw [OrientedCut.involution] at it
    exact ⟨t,tz,weak aa,it⟩
  have f := DensePrefixTailRepair.cauchy cf
    (DensePrefixTailRepair.from_box (LocalBoundTailRepair.box (strict_flip.mpr ac) (left_flip q)))
  exact ⟨sl,CleanCut.cut sl (flip_cauchy.mpr f)⟩

theorem restore (g : Integrates G a b) (s : Supply (ordinary H a b)) (e : Interior G H a b)
    (l : LeftBound H a b) (r : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H a b := by
  have cf : DensePrefixTailRepair.Cofinal H a b := by
    intro x ax xb
    obtain ⟨y,xy,yb⟩ := CutHost.dense (CutHost.embed.mpr xb)
    have xy' := CutHost.embed.mp xy
    have yb' := CutHost.embed.mp yb
    exact ⟨y,xy',weak yb',repair_left g s e l (TubePatch.smaller ax (weak xy')) yb'⟩
  exact ⟨s,CleanCut.cut s (DensePrefixTailRepair.cauchy cf
    (DensePrefixTailRepair.from_box (LocalBoundTailRepair.box (OrdinaryTag.supply.mp g.1).1 r)))⟩

#print axioms sum_flip
#print axioms late_flip
#print axioms left_flip
#print axioms inner_integrates
#print axioms repair_left
#print axioms restore
end TwoEndpointRepair
