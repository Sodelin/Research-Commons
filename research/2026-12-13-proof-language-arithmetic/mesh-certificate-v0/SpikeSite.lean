import SpikeAround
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


variable {P Q : Point → Prop}


-- Rounded uniform tests. Bounds from distinct neighbourhoods can be
-- checked at one common admitted output, not an infinite choice stream.
def floorTest (F : Data) (a b : Value) (T : Point) (p : Value) :=
  ∃ q, lt p q ∧ Around F a b T (fun W => W.L q)
def ceilTest (F : Data) (a b : Value) (T : Point) (q : Value) :=
  ∃ p, lt p q ∧ Around F a b T (fun W => W.U p)

theorem floor_of_ball (h : Around F a b T P) (w : P X)
    (g : ∀ Y Z, P Y → P Z → Radius Y Z d)
    (s : X.L r) (e : le (add l d) r) (pl : lt p l) :
    floorTest F a b T p := by
  obtain ⟨u,pu,ul⟩ := (rat l).core.left _ pl
  obtain ⟨v,rv,xv⟩ := X.core.left _ s
  refine ⟨u,pu,h.map ?_⟩
  intro W t
  exact (W.core.locate _ _ ul).resolve_right (fun f =>
    noLt (transV (single_corner (g X W w t) xv f) e) rv)

theorem ceil_of_ball (h : Around F a b T P) (w : P X)
    (g : ∀ Y Z, P Y → P Z → Radius Y Z d)
    (s : X.U l) (e : le (add l d) r) (rq : lt r q) :
    ceilTest F a b T q := by
  obtain ⟨u,ru,uq⟩ := (rat q).core.left _ rq
  refine ⟨u,uq,h.map ?_⟩
  intro W t
  apply (W.core.locate _ _ ru).resolve_left
  intro f
  obtain ⟨v,rv,wv⟩ := W.core.left _ f
  exact noLt (transV (single_corner (g W X t w) wv s) e) rv

theorem point_core (s : Active F a b T) (h : Small F a b T) :
    CutAudit.Core (floorTest F a b T) (ceilTest F a b T) := by
  constructor
  · rintro x ⟨p,xp,f⟩ ⟨q,qx,g⟩
    obtain ⟨W,l,r⟩ := (f.meet g).hit s
    exact noLt (weak (TubePatch.smaller qx (weak xp))) (CutAudit.separated W.core l r)
  · intro p q pq
    obtain ⟨r,pr,rq⟩ := (rat q).core.left _ pq
    obtain ⟨l,pl,lr⟩ := (rat r).core.left _ pr
    obtain ⟨t,rt,tq⟩ := (rat q).core.left _ rq
    obtain ⟨u,tu,uq⟩ := (rat q).core.left _ tq
    obtain ⟨m,e⟩ := oneRep (mulPos l.pos r.pos)
    obtain ⟨n,f⟩ := oneRep (mulPos t.pos u.pos)
    have g₁ : l.d*r.d ≤ stage (m+n) := e.symm ▸ TubeFTC.stageLe (Nat.le_add_right _ _)
    have g₂ : t.d*u.d ≤ stage (m+n) := f.symm ▸ TubeFTC.stageLe (Nat.le_add_left _ _)
    obtain ⟨P,c,d⟩ := h _ (positive (m+n))
    obtain ⟨W,w⟩ := c.hit s
    rcases W.core.locate _ _ rt with v|v
    · exact .inl (floor_of_ball c w d v (allowance lr _ g₁) pl)
    exact .inr (ceil_of_ball c w d v (allowance tu _ g₂) uq)
  · rintro p ⟨q,t,g⟩
    obtain ⟨r,i,j⟩ := (rat q).core.left _ t
    exact ⟨r,i,q,j,g⟩
  rintro q ⟨p,t,g⟩
  obtain ⟨r,i,j⟩ := (rat q).core.left _ t
  exact ⟨r,j,p,i,g⟩

open OrientedCut (neg)
private theorem return_left (x y : Value) : le (add (add (neg x) y) x) y := by
  rw [symV (neg x),assoc,symV (neg x),symV y]
  have a : Same (add x (neg x)) (atom 0) := by
    dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,atom]
    rw [timesComm (-x.v),timesNeg,timesComm x.d x.v,inverse,zeroTimes,zeroTimes]
  have g := both (asle a) (show le y y from refl _)
  rw [ze] at g
  exact g

def completed (s : Active F a b T) (h : Small F a b T) : Point where
  L := floorTest F a b T
  U := ceilTest F a b T
  core := point_core s h
  left := by
    obtain ⟨P,c,d⟩ := h _ (positive 0)
    obtain ⟨X,w⟩ := c.hit s
    obtain ⟨r,xr⟩ := X.left
    obtain ⟨p,pl⟩ := (rat (add (neg (unit (positive 0))) r)).left
    exact ⟨p,floor_of_ball c w d xr (return_left _ r) pl⟩
  right := by
    obtain ⟨P,c,d⟩ := h _ (positive 0)
    obtain ⟨X,w⟩ := c.hit s
    obtain ⟨l,xl⟩ := X.right
    obtain ⟨q,rq⟩ := (rat (add l (unit (positive 0)))).right
    exact ⟨q,ceil_of_ball c w d xl (refl _) rq⟩

#print axioms floor_of_ball
#print axioms ceil_of_ball
#print axioms point_core
#print axioms completed
end Spike.Stack
