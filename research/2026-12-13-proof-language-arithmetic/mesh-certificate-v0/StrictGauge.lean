import CutMesh
import GaugeCompact
set_option autoImplicit false
namespace StrictGauge
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic GaugeSupremum
open WindowSlope (le)
open AdjacentSplice (Same Sat)
open ReverseLocal (atPoint)
variable {P : Value → Family} {G : Value → Value → Prop} {a b x y t : Value}
variable {n m : Nat} {D u v j : Int}

-- Local strict secant oscillation against graph readings. The graph tag
-- need not be an endpoint, or even between the two endpoints.
def PatchTest (P : Value → Family) (G : Value → Value → Prop)
    (a b p q : Value) {j : Int} (hj : 0<j) :=
  ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l<r →
    a.v*D≤t*a.d → t*b.d≤b.v*D →
    CutAudit.lt p ⟨l,D,d⟩ → CutAudit.lt ⟨r,D,d⟩ q →
    CutAudit.lt p ⟨t,D,d⟩ → CutAudit.lt ⟨t,D,d⟩ q →
    Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    let W := PrimitiveIncrement.difference (atPoint P ⟨r,D,d⟩) (atPoint P ⟨l,D,d⟩)
    Lower W (EndpointTest.low d s hj (r-l) v) ∧ Upper W (EndpointTest.high d s hj (r-l) v)

def Strict (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, ∀ hj : 0<j, ∀ L U, CutAudit.Core L U →
    (∀ x, CutAudit.lt x a → L x) → (∀ y, CutAudit.lt b y → U y) →
    ∃ p q, L p ∧ U q ∧ PatchTest P G a b p q hj

-- Derive a gauge, rather than assuming selected neighborhoods or tags.
def radius (P : Value → Family) (G : Value → Value → Prop)
    (a b : Value) {j : Int} (hj : 0<j) (t : Value) (m : Nat) :=
  le a t ∧ le t b ∧ ∃ p q, PatchTest P G a b p q hj ∧
    ∀ y, (¬Sep (Int.ofNat m+1) y t) → (¬Sep (Int.ofNat m+1) t y) →
        CutAudit.lt p y ∧ CutAudit.lt y q

theorem charts (ab : le a b) (h : Strict P G a b) (hj : 0<j) (n : Nat) :
    Charts a b (radius P G a b hj) n := by
  intro L U c lo hi
  obtain ⟨p,q,l,r,u⟩ := h j hj L U c lo hi
  obtain ⟨x,y,t,m,lx,uy,at',tb,patch,ok⟩ := CutMesh.shrink ab c lo hi l r n
  exact ⟨x,y,t,m,lx,uy,at',tb,⟨at',tb,p,q,u,ok⟩,fun z _ _ => patch z⟩

private theorem tr (h : le a x) (g : le x b) : le a b := by
  have l := scale b.pos h
  have r := scale a.pos g
  apply unscale x.pos
  simp only [slide,timesComm,switch] at l r ⊢
  exact tri l r

private theorem eqle (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e]; exact refl _

theorem stable {hj : 0<j} (r : radius P G a b hj x m) (e : Same x y) :
    radius P G a b hj y m := by
  obtain ⟨l,h,p,q,g,t⟩ := r
  have xy := eqle e
  have yx := eqle (show Same y x from e.symm)
  refine ⟨tr l xy,tr yx h,p,q,g,?_⟩
  intro z u v
  exact t z (fun i => u (CutMesh.right (positive m) xy i))
    (fun i => v (CutMesh.left (positive m) yx i))

private theorem small (d : 0<D) (g : (Int.ofNat m+1)*(v-u)<D) :
    ¬Sep (Int.ofNat m+1) ⟨u,D,d⟩ ⟨v,D,d⟩ := by
  intro h
  change D*D≤(Int.ofNat m+1)*(v*D-u*D) at h
  rw [←subTimes,←slide,timesComm ((Int.ofNat m+1)*(v-u))] at h
  exact noLt (unscale d h) g

private theorem rev (d : 0<D) (e : u≤v) :
    ¬Sep (Int.ofNat m+1) ⟨v,D,d⟩ ⟨u,D,d⟩ :=
  fun h => noLt (rightScale d e) (RelationalTail.pos (positive m) h)

theorem adapted (ab : le a b) (h : Strict P G a b)
    (supply : ∀ t, le a t → le t b → ∃ y, Sat G t y)
    (loc : ∀ j : Int, ∀ hj : 0<j, ∀ n, Locate a b (radius P G a b hj) n) :
    GaugeWindow.Adapted P G a b := by
  intro j hj
  refine ⟨radius P G a b hj,GaugeCompact.cover ab (charts ab h hj) (loc j hj)
    (fun _ _ _ s e => stable s e) (fun _ _ r => supply _ r.1 r.2.1),?_⟩
  intro D S d s l r t v al rb lr endpoint m rad fine g
  obtain ⟨at',tb,p,q,test,ball⟩ := rad
  have enter := ball ⟨t,D,d⟩ (rev d (refl _)) (rev d (refl _))
  apply test D S d s l r t v al rb lr at' tb _ _ enter.1 enter.2 g
  · rcases endpoint with e | e
    · rw [←e]; exact enter.1
    rw [e] at ball
    exact (ball _ (small d fine) (rev d (weak lr))).1
  · rcases endpoint with e | e
    · rw [e] at ball
      exact (ball _ (rev d (weak lr)) (small d fine)).2
    rw [←e]; exact enter.2

#print axioms charts
#print axioms stable
#print axioms adapted
end StrictGauge
