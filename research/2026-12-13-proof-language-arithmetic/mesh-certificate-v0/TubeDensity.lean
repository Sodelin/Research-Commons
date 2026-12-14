import FamilyDensity
set_option autoImplicit false
namespace TubeFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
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

open FamilyFTC (Total trans)
open MetricChart (Close)
open GridReadout (Tube)

-- H may omit tags or admit many differently encoded ordinate families.
-- Only supplied families participate, to exclude vacuous late comparisons.
abbrev NameGraph := Value → Family → Prop
def Accept (H : NameGraph) (t : Value) (V : Family) := H t V ∧ Supply V
def Domain (H : NameGraph) (a b : Value) :=
  ∀ t p q, le a t → le t b → lt p t → lt t q →
    ∃ x V, le a x ∧ le x b ∧ lt p x ∧ lt x q ∧ Accept H x V

def Local (P : Value → Family) (H : NameGraph) (a b : Value) (k m : Int) :=
  ∀ x y t V, le a x → ∀ xy : lt x y, le y b → ¬Sep m x y →
    (t=x ∨ t=y) → Accept H t V → ∃ n, ∀ p q v,
      Late (P x) n p → Late (P y) n q → Late V n v →
        Near k (RawRatio.rising x y (add q (neg p)) xy) v

def Secants (P : Value → Family) (H : NameGraph) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ Local P H a b k m

variable {H : NameGraph} {U V : Family}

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




theorem adjacent (s : Total P a b) (e : Local P H a b (2*k) m)
    (ax : le a x) (xy : lt x y) (yb : le y b) (small : ¬Sep m x y)
    (p : Accept H x U) (q : Accept H y V) : Close k U V := by
  obtain ⟨i,h⟩ := e x y x U ax xy yb small (.inl rfl) p
  obtain ⟨j,g⟩ := e x y y V ax xy yb small (.inr rfl) q
  obtain ⟨r,f⟩ := s _ ax (trans (weak xy) yb) (i+j)
  obtain ⟨t,d⟩ := s _ (trans ax (weak xy)) yb (i+j)
  refine ⟨i+j,?_⟩
  intro u v a' b'
  have l := h r t u (lower_cutoff (Nat.le_add_right _ _) f)
    (lower_cutoff (Nat.le_add_right _ _) d) (lower_cutoff (Nat.le_add_right _ _) a')
  have o := g r t v (lower_cutoff (Nat.le_add_left _ _) f)
    (lower_cutoff (Nat.le_add_left _ _) d) (lower_cutoff (Nat.le_add_left _ _) b')
  exact ⟨fun bad => (RelationalTail.split bad _).elim l.2 o.1,
    fun bad => (RelationalTail.split bad _).elim o.2 l.1⟩

theorem coincident (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hk : 0<k) (ax : le a x) (eq : Same x y) (yb : le y b)
    (p : Accept H x U) (q : Accept H y V) : Close k U V := by
  have d : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,r,e⟩ := h (2*(2*k)) (mulPos (positive 1) d)
  have xb : le x b := carryLe eq.symm rfl yb
  have ay : le a y := carryLe rfl eq ax
  have o : Dense (fun t _ => ∃ Z, Accept H t Z) a b := by
    intro t l r f z i j
    obtain ⟨w,Z,t',b',u,v,c⟩ := g _ _ _ f z i j
    exact ⟨w,w,t',b',u,v,Z,c⟩
  obtain ⟨t,_,l,b',⟨W,f⟩,z,o'⟩ := puncture ab o ax xb r
  rcases o' with i|i
  · have j := adjacent s e ax i b' z.1 p f
    have k' := adjacent s e ay (carryLt eq rfl i) b' (fun u => z.1 (carrySep eq.symm rfl u)) q f
    exact NamedContinuity.join f.2 j (NamedContinuity.reverse k')
  have j := adjacent s e l i xb z.2 f p
  have k' := adjacent s e l (carryLt rfl eq i) yb (fun u => z.2 (carrySep rfl eq.symm u)) f q
  exact NamedContinuity.join f.2 (NamedContinuity.reverse j) k'

theorem uniform (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ x y U V, le a x → le x b → le a y → le y b →
      Accept H x U → Accept H y V → Near m x y → Close k U V := by
  obtain ⟨m,hm,e⟩ := h (2*k) (mulPos (positive 1) hk)
  refine ⟨m,hm,?_⟩
  intro x y u v ax xb ay yb p q z
  by_cases i : x.v*y.d<y.v*x.d
  · exact adjacent s e ax i yb z.1 p q
  by_cases j : y.v*x.d<x.v*y.d
  · exact NamedContinuity.reverse (adjacent s e ay j xb z.2 q p)
  exact coincident ab s g h hk ax (anti (order j) (order i)) yb p q

theorem agree (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (ax : le a x) (eq : Same x y) (yb : le y b)
    (p : Accept H x U) (q : Accept H y V) : Agree U V := by
  constructor <;> intro k hk <;> obtain ⟨n,e⟩ := coincident ab s g h hk ax eq yb p q
  · exact ⟨n,fun _ _ a b => (e _ _ a b).2⟩
  exact ⟨n,fun _ _ a b => (e _ _ b a).1⟩

theorem stable (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (ax : le a x) (xb : le x b) (p : Accept H x U) :
    Cauchy U ∧ IsCut U :=
  let c := (agree ab s g h ax rfl xb p p).1
  ⟨c,CleanCut.cut p.2 c⟩

#print axioms adjacent
#print axioms coincident
#print axioms uniform
#print axioms agree
#print axioms stable
end TubeFTC
