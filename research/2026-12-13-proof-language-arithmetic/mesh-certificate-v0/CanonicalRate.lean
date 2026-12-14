import CanonicalCut
import PrimitiveRecode
import ZeroOrdinary
set_option autoImplicit false
namespace CanonicalRate
open ModulusZone (Value)
open SignedOrderCore
open CutAudit (lt Core)
open RelationalTail (Family Supply Cauchy Lower Upper Sep)
open NamedGraph (Agree constant)
open WindowSlope (le)
open ReverseLocal (atPoint)
open CanonicalCut (name)
variable {P : Value → Family} {G : Value → Value → Prop} {a b x : Value}

-- Both center coordinates are given directly by cuts. No choice of
-- approximating sequence for the abscissa or primitive ordinate.
def Derivative (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ H I V W, Core H I ∧ (∃ h, H h) ∧ (∃ i, I i) ∧
      Core V W ∧ (∃ v, V v) ∧ (∃ w, W w) ∧ CenteredGraph.Trap G a b L U V W ∧
      (∀ x, le a x → le x b → ¬L x → ¬U x →
        (∀ t, H t → Lower (atPoint P x) t) ∧ (∀ t, I t → Upper (atPoint P x) t)) ∧
      PrimitiveRate.Probe P a b (name L U) (name H I) L U V W

private theorem fixed (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

private theorem stable (x : Value) : Cauchy (constant x) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,i⟩ ⟨_,_,j⟩ bad
  change y=x at i
  change z=x at j
  rw [i,j] at bad
  exact noLt (refl _) (RelationalTail.pos hk bad)

private theorem wide (a b : Value) : ∃ p q, lt p a ∧ lt b q := by
  have self (x : Value) : ¬Sep 1 x x :=
    fun h => noLt (refl _) (RelationalTail.pos (positive 0) h)
  exact ⟨_,_,((GaugeBalls.interval (positive 0)).mpr ⟨self a,self a⟩).1,
    ((GaugeBalls.interval (positive 0)).mpr ⟨self b,self b⟩).2⟩

theorem realize (h : Derivative P G a b) (s : EndpointTest.Supplied P a b) :
    PrimitiveRate.Derivative P G a b := by
  intro L U c lo hi
  obtain ⟨p,q,l,r⟩ := wide a b
  obtain ⟨sx,cx,e⟩ := CanonicalCut.realize c (lo p l) (hi q r)
  obtain ⟨H,I,V,W,d,⟨_,v⟩,⟨_,w⟩,k,m,n,t,f,z⟩ := h L U c lo hi
  obtain ⟨sm,cm,_⟩ := CanonicalCut.realize d v w
  refine ⟨_,_,V,W,sx,cx,e,sm,cm,k,m,n,t,?_,z⟩
  intro x ax xb same
  have u := FixedSorted.both (fixed x) sx same x
  have bdy := RationalAnchor.boundary (F:=constant x) (q:=x)
    (fun n => ⟨x,⟨n,Nat.le_refl _,rfl⟩,rfl⟩)
  obtain ⟨i,j⟩ := f x ax xb (fun g => bdy.1 (u.1.mpr ((e x).1.mpr g)))
    (fun g => bdy.2 (u.2.mpr ((e x).2.mpr g)))
  exact CanonicalCut.agree d v w (s _ ax xb) i j

theorem normalize (h : PrimitiveRate.Derivative P G a b) (s : EndpointTest.Supplied P a b) :
    Derivative P G a b := by
  have cp {x : Value} := PositiveOrdinary.primitive (x:=x) (PrimitiveRate.derivative h s)
  intro L U c lo hi
  obtain ⟨p,q,l,r⟩ := wide a b
  obtain ⟨X,M,V,W,sx,cx,e,sm,cm,d,v,w,t,f,z⟩ := h L U c lo hi
  have ix := CanonicalCut.agree c (lo p l) (hi q r) sx
    (fun x => (e x).1.mpr) (fun x => (e x).2.mpr)
  have tx := CanonicalCut.supply c (lo p l) (hi q r)
  have y := CleanCut.cut sm cm
  have m : Core (Lower M) (Upper M) :=
    ⟨fun _ => RelationalTail.disjoint sm,y.located,y.rounded_lower,y.rounded_upper⟩
  obtain ⟨⟨o,u⟩,⟨j,i⟩⟩ := CleanCut.inhabited sm cm
  have im := CanonicalCut.agree m u i sm (fun _ g => g) (fun _ g => g)
  have tm := CanonicalCut.supply m u i
  refine ⟨_,_,V,W,m,⟨o,u⟩,⟨j,i⟩,d,v,w,t,?_,?_⟩
  · intro x ax xb nl nu
    have same : Agree (constant x) X := by
      constructor
      · apply PositiveComparison.closed (stable x) cx
        rintro ⟨k,hk,n,g⟩
        exact nu ((e x).2.mp ⟨k,hk,n,fun y hy => g _ _ hy ⟨n,Nat.le_refl _,rfl⟩⟩)
      apply PositiveComparison.closed cx (stable x)
      rintro ⟨k,hk,n,g⟩
      exact nl ((e x).1.mp ⟨k,hk,n,fun y hy => g _ _ ⟨n,Nat.le_refl _,rfl⟩ hy⟩)
    have bth := FixedSorted.both (s _ ax xb) sm (f x ax xb same)
    exact ⟨fun r => (bth r).1.mpr,fun r => (bth r).2.mpr⟩
  intro l' u' vl wu
  obtain ⟨p',q',lp,uq,F,T⟩ := z l' u' vl wu
  refine ⟨p',q',lp,uq,?_,?_⟩
  · intro x ax px lx
    have xb : le x b := order (fun bad => c.apart x lx (hi x bad))
    have sf := s _ ax xb
    have cf := cp ax xb
    have shift := PrimitiveRecode.probes (fixed x) sx sf sm (stable x) cx cf cm
      (PrimitiveRate.left ((e x).1.mpr lx)) ⟨stable x,stable x⟩ ix ⟨cf,cf⟩ im (fixed x) tx sf tm
    have obs := F x ax px lx
    exact ⟨(shift _).1.mp obs.1,(shift _).2.mp obs.2⟩
  intro x xb xq ux
  have ax : le a x := order (fun bad => c.apart x (lo x bad) ux)
  have sf := s _ ax xb
  have cf := cp ax xb
  have shift := PrimitiveRecode.probes sx (fixed x) sm sf cx (stable x) cm cf
    (PrimitiveRate.right ((e x).2.mpr ux)) ix ⟨stable x,stable x⟩ im ⟨cf,cf⟩ tx (fixed x) tm sf
  have obs := T x xb xq ux
  exact ⟨(shift _).1.mp obs.1,(shift _).2.mp obs.2⟩

theorem criterion (s : EndpointTest.Supplied P a b) :
    Derivative P G a b ↔ PrimitiveRate.Derivative P G a b :=
  ⟨fun h => realize h s,fun h => normalize h s⟩

theorem ordinary (ab : le a b) (dense : DenseGauge.Dense G a b)
    (h : Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (bar : lt a b → GaugeBar.Bar a b) : GaugeOrdinary.Conclusion P G a b :=
  ZeroOrdinary.ordinary ab dense (PrimitiveRate.derivative (realize h s) s) s bar

#print axioms realize
#print axioms normalize
#print axioms criterion
#print axioms ordinary
end CanonicalRate
