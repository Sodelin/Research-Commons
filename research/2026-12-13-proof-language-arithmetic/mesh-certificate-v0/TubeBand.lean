import TubeDensity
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
variable {H : NameGraph} {U V : Family}

open FamilyFTC (Band positive_edge zero_edge compose)

-- Each admitted tag uses its *own* depth to certify its rational ordinate.
-- No stage-n diagonal, no selector, no equality requirement on witnesses.
def graph (H : NameGraph) (j : Int) : Graph := fun t v =>
  ∃ V, Accept H t V ∧ Tube j V v

def ordinary (H : NameGraph) (x y : Value) : Family :=
  fun n v => Sum (graph H (stage n)) (stage n) x y v

theorem dense (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hj : 0<j) : Dense (graph H j) a b := by
  intro t p q at' tb pt tq
  obtain ⟨x,V,ax,xb,px,xq,c⟩ := g _ _ _ at' tb pt tq
  obtain ⟨i,f⟩ := (stable ab s g h ax xb c).1 j hj
  obtain ⟨v,r⟩ := c.2 i
  exact ⟨x,v,ax,xb,px,xq,V,c,i,fun _ z => ⟨f _ _ z r,f _ _ r z⟩⟩

theorem localize (e : Local P H a b (2*k) m) (hk : 0<k) (j' : 2*k ≤ j) :
    FamilyFTC.Local P (graph H j) a b k m := by
  rintro x y t v ax xy yb sm edge ⟨V,c,i,r⟩
  obtain ⟨n,f⟩ := e _ _ _ _ ax xy yb sm edge c
  obtain ⟨z,p⟩ := c.2 (n+i)
  have g := RationalProgram.clip (show 0<2*k from mulPos (positive 1) hk) j'
    (r _ (lower_cutoff (Nat.le_add_left _ _) p))
  refine ⟨n,?_⟩
  intro u w l o
  have q := f u w z l o (lower_cutoff (Nat.le_add_right _ _) p)
  exact ⟨fun bad => (RelationalTail.split bad z).elim q.1 g.2,
    fun bad => (RelationalTail.split bad z).elim g.1 q.2⟩

theorem compatible (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (ax : le a x) (eq : Same x y) (yb : le y b) :
    Agree (P x) (P y) := by
  obtain ⟨m,hm,e⟩ := h 2 (positive 1)
  exact FamilyFTC.agree ab s (dense ab s g h (positive 1)) hm
    (localize e (positive 0) (refl 2)) ax eq yb

theorem endpoint (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hk : 0<k) (e : FamilyFTC.Local P G a b k m)
    (ax : le a x) (xy : le x y) (yb : le y b) (small : ¬Sep m x y)
    (edge : t=x ∨ t=y) (tag : G t v) : Band P x y (area x y v) hk := by
  by_cases l : x.v*y.d < y.v*x.d
  · exact positive_edge hk e ax l yb small edge tag
  have z := anti xy (order l)
  exact zero_edge hk z (compatible ab s g h ax z yb) v

theorem cell (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hk : 0<k) (hm : 0<m) (e : FamilyFTC.Local P G a b k m)
    (ax : le a x) (yb : le y b) (xt : le x t) (ty : le t y) (small : ¬Sep m x y)
    (tag : G t v) : Band P x y (area x y v) hk := by
  have l := endpoint ab s g h hk e ax xt (trans ty yb) (fun z => small (CutMesh.right hm ty z)) (.inr rfl) tag
  have r := endpoint ab s g h hk e (trans ax xt) ty yb (fun z => small (CutMesh.left hm xt z)) (.inl rfl) tag
  have o := compose (s _ (trans ax xt) (trans ty yb)) l r
  have z := GaugeLedger.telescope x t y v
  intro j hj
  obtain ⟨n,f⟩ := o j hj
  refine ⟨n,?_⟩
  intro p q hp hq
  obtain ⟨d,c,u,w⟩ := f _ _ hp hq
  exact ⟨d,c,carryLe rfl (carryAdd z rfl) u,carryLe z rfl w⟩

theorem sums (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hk : 0<k) (hm : 0<m) (e : FamilyFTC.Local P G a b k m)
    (fine : m≤j) (ax : le a x) (yb : le y b) (r : Sum G j x y v) :
    Band P x y v hk := by
  induction r with
  | leaf xy t u v w =>
    exact cell ab s g h hk hm e ax yb u v
      (fun z => t (tri z (rightScale ((gap _ _).mp xy) fine))) w
  | join p q l r =>
    have tx := trans ax (weak (OrdinaryTag.positive_span p))
    have tb := trans (weak (OrdinaryTag.positive_span q)) yb
    exact compose (s _ tx tb) (l ax tb) (r tx yb)


#print axioms dense
#print axioms localize
#print axioms compatible
#print axioms endpoint
#print axioms cell
#print axioms sums
end TubeFTC
