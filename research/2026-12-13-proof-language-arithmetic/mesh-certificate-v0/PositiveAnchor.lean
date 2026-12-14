import PositiveComparison
import LebesgueMargin
set_option autoImplicit false
namespace PositiveAnchor
open ModulusZone (Value)
open SignedOrderCore
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedGraph (constant Agree)
open ReverseLocal (atPoint)
open WindowSlope (le)
open CutAudit (lt Core)
open AnchoredMean (Up)
open PositiveComparison (Hits closed)
variable {X : Family} {a b x : Value} {P : Value → Family} {G : Value → Value → Prop}

def Derivative (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ X M V W, Supply X ∧ Cauchy X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      Supply M ∧ Cauchy M ∧ Core V W ∧ (∃ v, V v) ∧ (∃ w, W w) ∧
      CenteredGraph.Trap G a b L U V W ∧
      (∀ x, le a x → le x b → Agree (constant x) X → Agree (atPoint P x) M) ∧
      ∀ l u, V l → W u → ∃ p q, L p ∧ U q ∧
        (∀ x, le a x → lt p x → L x → Hits (constant x) (atPoint P x) X M l u) ∧
        (∀ y, le y b → lt y q → U y → Hits X M (constant y) (atPoint P y) l u)

private theorem bottom (h : Up (constant x) X) : Lower X x := by
  obtain ⟨k,hk,n,t⟩ := h
  exact ⟨k,hk,n,fun y g => t x y ⟨n,Nat.le_refl _,rfl⟩ g⟩

private theorem top (h : Up X (constant x)) : Upper X x := by
  obtain ⟨k,hk,n,t⟩ := h
  exact ⟨k,hk,n,fun y g => t y x g ⟨n,Nat.le_refl _,rfl⟩⟩

private theorem constC (x : Value) : Cauchy (constant x) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,a⟩ ⟨_,_,b⟩ h
  change y=x at a
  change z=x at b
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)

private theorem constS (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

theorem brackets (h : Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (c : ∀ x, le a x → le x b → Cauchy (atPoint P x)) : PointBracket.AtEvery P G a b := by
  intro L U core left right
  obtain ⟨X,M,V,W,sx,cx,e,sm,cm,d,v,w,trap,eq,test⟩ := h L U core left right
  refine ⟨X,M,V,W,sx,cx,e,sm,cm,d,v,w,trap,?_⟩
  intro l u vl wu
  obtain ⟨p,q,lp,uq,A,B⟩ := test l u vl wu
  refine ⟨p,q,lp,uq,?_,?_⟩
  · intro x ax px nx
    have xb : le x b := order (fun bad => nx (right _ bad))
    exact PositiveComparison.compare (constS x) sx (s x ax xb) sm (constC x) cx (c x ax xb) cm
      (closed (constC x) cx (fun z => nx ((e x).2.mp (top z)))) (eq x ax xb)
      (fun z => A x ax px ((e x).1.mp (bottom z)))
  intro y yb yq ny
  have ay : le a y := order (fun bad => ny (left _ bad))
  have symm {F G : Family} (t : Agree F G) : Agree G F := ⟨t.2,t.1⟩
  exact PositiveComparison.compare sx (constS y) sm (s y ay yb) cx (constC y) cm (c y ay yb)
    (closed cx (constC y) (fun z => ny ((e y).1.mp (bottom z))))
    (fun r => symm (eq y ay yb (symm r)))
    (fun z => B y yb yq ((e y).2.mp (top z)))

theorem ordinary (ab : lt a b) (dense : DenseGauge.Dense G a b)
    (h : Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → GaugeBar.Bar x y)
    (c : ∀ x, le a x → le x b → Cauchy (atPoint P x)) :
    GaugeOrdinary.Conclusion P G a b :=
  LebesgueMargin.ordinary ab dense (PointBracket.pointwise (brackets h s c)) s bars
    (c a (refl _) (weak ab)) (c b (weak ab) (refl _))
#print axioms brackets
#print axioms ordinary
end PositiveAnchor
