import SpikeRestored
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


-- The image filter can be built directly from the raw graph.
-- No witness at T, global mesh, or sequence of selected values is required.
def Around (F : Data) (a b : Value) (T : Point) (P : Point → Prop) :=
  ∃ p q, T.L p ∧ T.U q ∧
    ∀ V W, Inside a b V → V.L p → V.U q → F V W → P W

def Active (F : Data) (a b : Value) (T : Point) :=
  ∀ p q, T.L p → T.U q → ∃ V W : Point, Inside a b V ∧ V.L p ∧ V.U q ∧ F V W

def Small (F : Data) (a b : Value) (T : Point) :=
  ∀ k, ∀ hk : 0<k, ∃ P, Around F a b T P ∧ ∀ X Y, P X → P Y → Radius X Y (unit hk)

variable {P Q : Point → Prop}

theorem active (s : Supply (ordinary F (rat a) (rat b))) (t : Inside a b T) :
    Active F a b T := by
  intro p q l r
  obtain ⟨u,v,xu,pu,uv,vq,yv⟩ := slit (CutHost.embed.mpr (Path.window s)) t l r
  obtain ⟨V,W,a',b',f⟩ := Path.interior_tag s xu uv yv
  exact ⟨V,W,bounded_tag xu a' b' yv,CutAudit.down V.core pu a',CutAudit.up V.core vq b',f⟩

theorem Around.map (h : Around F a b T P) (f : ∀ W, P W → Q W) :
    Around F a b T Q := by
  obtain ⟨p,q,l,r,e⟩ := h
  exact ⟨p,q,l,r,fun V W i v w g => f W (e V W i v w g)⟩

theorem Around.meet (h : Around F a b T P) (g : Around F a b T Q) :
    Around F a b T (fun W => P W ∧ Q W) := by
  obtain ⟨p,q,l,r,e⟩ := h
  obtain ⟨u,v,f,j,d⟩ := g
  obtain ⟨x,tx,px,ux⟩ : ∃ x, T.L x ∧ le p x ∧ le u x := by
    by_cases s : p.v*u.d<u.v*p.d
    · exact ⟨u,f,weak s,refl _⟩
    exact ⟨p,l,refl _,order s⟩
  obtain ⟨y,ty,yq,yv⟩ : ∃ y, T.U y ∧ le y q ∧ le y v := by
    by_cases s : q.v*v.d<v.v*q.d
    · exact ⟨q,r,refl _,weak s⟩
    exact ⟨v,j,order s,refl _⟩
  refine ⟨x,y,tx,ty,?_⟩
  intro V W i a' b' h
  exact ⟨e V W i (CutAudit.down V.core px a') (CutAudit.up V.core yq b') h,
    d V W i (CutAudit.down V.core ux a') (CutAudit.up V.core yv b') h⟩

theorem Around.hit (h : Around F a b T P) (s : Active F a b T) : ∃ W, P W := by
  obtain ⟨p,q,l,r,e⟩ := h
  obtain ⟨V,W,i,v,w,f⟩ := s p q l r
  exact ⟨W,e V W i v w f⟩

theorem small_of_limit (h : LimitAt F a b T Z) : Small F a b T := by
  intro k hk
  have h' := mulPos (positive 1) hk
  refine ⟨fun W => Radius Z W (unit h'),h _ h',?_⟩
  exact fun _ _ x y => relax (triangle (reverse_radius x) y) (asle (half_allowance hk))

theorem single_corner (h : Radius X Y d) (l : X.L p) (r : Y.U q) : le p (add q d) := by
  have g := corner (stationary X) h l r
  rw [ze] at g
  exact g

theorem allowance (pq : lt p q) (hk : 0<k) (h : p.d*q.d≤k) :
    le (add p (unit hk)) q := by
  have g := scale hk (show 1≤q.v*p.d-p.v*q.d from (gap _ _).mp pq)
  rw [timesComm _ 1,Int.one_mul,timesSub] at g
  have e := orderJoin (tri h g) (refl (k*(p.v*q.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at e
  dsimp only [le,add,AdjacentSplice.plus,unit]
  rw [distributeLeft,Int.one_mul,comm]
  simp only [slide,timesComm,switch] at e ⊢
  exact e

#print axioms active
#print axioms Around.map
#print axioms Around.meet
#print axioms Around.hit
#print axioms small_of_limit
#print axioms single_corner
#print axioms allowance
end Spike.Stack
