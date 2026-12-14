import FamilyRecovery
import WindowFTC
set_option autoImplicit false
namespace FamilyFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open WindowFTC (Law Limit)

private theorem puncture (ab : lt a b) (g : Dense G a b) (ax : le a x) (xb : le x b)
    (hm : 0<m) : ∃ t v, le a t ∧ le t b ∧ G t v ∧ Near m x t ∧ (lt x t ∨ lt t x) := by
  have notSep : ¬Sep m x x := fun h => noLt (refl _) (RelationalTail.pos hm h)
  have h := (interval hm).mpr ⟨notSep,notSep⟩
  by_cases l : x.v*b.d < b.v*x.d
  · have i := FreeReflection.interior (G:=fun t v => G t v ∧ lt x t) g ax l (refl _)
      (fun _ _ p _ q => ⟨q,p⟩)
    obtain ⟨t,v,xt,tb,u,w,tv,r⟩ := i x _ _ (refl _) (weak l) h.1 h.2
    have z := (interval (t:=x) (x:=t) hm).mp ⟨u,w⟩
    exact ⟨t,v,trans ax xt,tb,tv,⟨z.2,z.1⟩,.inl r⟩
  have l' : lt a x := by
    apply ltUnscale b.pos
    have p := ltScale x.pos ab
    have q := scale a.pos (order l)
    simp only [slide,switch,timesComm] at p q ⊢
    exact tri p q
  have i := FreeReflection.interior (G:=fun t v => G t v ∧ lt t x) g (refl _) l' xb
    (fun _ _ _ p q => ⟨q,p⟩)
  obtain ⟨t,v,at',tx,u,w,tv,r⟩ := i x _ _ (weak l') (refl _) h.1 h.2
  have z := (interval (t:=x) (x:=t) hm).mp ⟨u,w⟩
  exact ⟨t,v,at',trans tx xb,tv,⟨z.2,z.1⟩,.inr r⟩



-- Two independent derivative tests share one pair of late endpoint samples.
-- Spatial and ordinate precision are not identified.
theorem adjacent (s : Total P a b) (e : Local P G a b (2*k) m)
    (ax : le a x) (xy : lt x y) (yb : le y b) (small : ¬Sep m x y)
    (p : G x u) (q : G y v) : Near k u v := by
  obtain ⟨i,h⟩ := e x y x u ax xy yb small (.inl rfl) p
  obtain ⟨j,g⟩ := e x y y v ax xy yb small (.inr rfl) q
  obtain ⟨r,f⟩ := s _ ax (trans (weak xy) yb) (i+j)
  obtain ⟨t,d⟩ := s _ (trans ax (weak xy)) yb (i+j)
  have l := h r t (lower_cutoff (Nat.le_add_right _ _) f) (lower_cutoff (Nat.le_add_right _ _) d)
  have o := g r t (lower_cutoff (Nat.le_add_left _ _) f) (lower_cutoff (Nat.le_add_left _ _) d)
  exact ⟨fun bad => (RelationalTail.split bad _).elim l.2 o.1,
    fun bad => (RelationalTail.split bad _).elim o.2 l.1⟩

-- For coincident codes use an arbitrarily close, strictly apart admitted tag.
theorem coincident (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (h : Secants P G a b) (hk : 0<k) (ax : le a x) (eq : Same x y) (yb : le y b)
    (p : G x u) (q : G y v) : Near k u v := by
  have d : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,r,e⟩ := h (2*(2*k)) (mulPos (positive 1) d)
  have xb : le x b := carryLe eq.symm rfl yb
  have ay : le a y := carryLe rfl eq ax
  obtain ⟨t,w,l,o,f,z,b'⟩ := puncture ab g ax xb r
  rcases b' with i|i
  · have j := adjacent s e ax i o z.1 p f
    have k' := adjacent s e ay (carryLt eq rfl i) o (fun u => z.1 (carrySep eq.symm rfl u)) q f
    exact ⟨fun bad => (RelationalTail.split bad w).elim j.1 k'.2,
      fun bad => (RelationalTail.split bad w).elim k'.1 j.2⟩
  have j := adjacent s e l i xb z.2 f p
  have k' := adjacent s e l (carryLt rfl eq i) yb (fun u => z.2 (carrySep rfl eq.symm u)) f q
  exact ⟨fun bad => (RelationalTail.split bad w).elim j.2 k'.1,
    fun bad => (RelationalTail.split bad w).elim k'.2 j.1⟩

theorem density (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (h : Secants P G a b) : RationalDensity.Uniform G a b := by
  intro k hk
  obtain ⟨m,hm,e⟩ := h (2*k) (mulPos (positive 1) hk)
  refine ⟨m,hm,?_⟩
  intro x y u v ax xb ay yb p q z
  by_cases i : x.v*y.d<y.v*x.d
  · exact adjacent s e ax i yb z.1 p q
  by_cases j : y.v*x.d<x.v*y.d
  · have r := adjacent s e ay j xb z.2 q p
    exact ⟨r.2,r.1⟩
  exact coincident ab s g h hk ax (anti (order j) (order i)) yb p q

theorem forward (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (h : Secants P G a b) {T : Point} (e : Inside a b T) :
    ∃ V, Law G a b T V ∧ Adheres G a b T V ∧
      (∀ Z, Adheres G a b T Z → CutHost.Same V Z) ∧ Limit G a b T V := by
  obtain ⟨p,q,_⟩ := recover ab s g h (refl _) ab (refl _)
  exact WindowFTC.derivative p q e
    (RationalDensity.thin (weak ab) g (density ab s g h) T.L T.U ⟨T.core,e⟩)

#print axioms adjacent
#print axioms coincident
#print axioms density
#print axioms forward
end FamilyFTC
