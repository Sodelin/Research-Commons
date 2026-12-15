import SpikeLipschitz
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Scatter
variable {hi : 0<i} {hk : 0<k} {p q : Value}


namespace Transform
open OrientedCut (neg involution)
variable {m : Int} {R₀ : Data}


theorem unadd (s : le (add x z) (add y z)) : le x y := by
  rw [symV x z,symV y z] at s
  exact transV (asle (Directed.cancel z x).symm) (transV
    (both s (show le (neg z) (neg z) from refl _)) (asle (Directed.cancel z y)))

theorem strict_add (s : lt x y) (z : Value) : lt (add x z) (add y z) := by
  by_cases e : (add x z).v*(add y z).d < (add y z).v*(add x z).d
  · exact e
  exact False.elim (noLt (unadd (x:=y) (y:=x) (z:=z) (order e)) s)

theorem linear_gap (r : le (width x y) d) : le y (add x d) := by
  unfold width at r
  rw [symV] at r
  have g := Directed.subtract (x:=neg x) (y:=y) (f:=id) (.inl rfl)
    (show le (neg x) (neg x) from refl _) (b:=d) r
  rw [involution,symV] at g
  exact g

theorem cap (hm : 0<m) (g : Lip R₀ m)
    (h : R₀ A C) (j : R₀ B D)
    (u : A.L p ∧ A.U q) (v : B.L p ∧ B.U q) (l : C.U x) (r : D.L y) :
    le y (add x (pump m (width p q))) := by
  by_cases w : x.v*y.d < y.v*x.d
  · obtain ⟨a,b,e,t⟩ := g _ _ _ _ h j x y l r w
    apply linear_gap
    apply transV t
    apply elevate hm
    rcases e with ⟨s,t⟩|⟨s,t⟩
    · exact rank (weak (CutAudit.separated A.core u.1 s))
        (weak (CutAudit.separated B.core t v.2))
    exact rank (weak (CutAudit.separated B.core v.1 s))
      (weak (CutAudit.separated A.core t u.2))
  apply transV (show le y x from order w)
  apply rightward
  have p' := (gap _ _).mp (CutAudit.separated A.core u.1 u.2)
  dsimp only [le,atom,pump]
  rw [zeroTimes,timesComm _ 1,Int.one_mul,numerator]
  exact weak (mulPos hm p')

theorem right_test (s : ∀ x y, C.U x → D.L y → le y (add x d)) (u : C.U x) :
    D.U (add x d) := by
  obtain ⟨a,l,r⟩ := C.core.right x u
  rcases D.core.locate _ _ (strict_add l d) with e|e
  · obtain ⟨b,i,j⟩ := D.core.left _ e
    exact False.elim (noLt (s _ _ r j) i)
  exact e

theorem left_test (s : ∀ x y, C.U x → D.L y → le y (add x d)) (u : D.L y) :
    C.L (add y (neg d)) := by
  obtain ⟨a,l,r⟩ := D.core.left y u
  rcases C.core.locate _ _ (strict_add l (neg d)) with e|e
  · exact e
  obtain ⟨b,i,j⟩ := C.core.right _ e
  have z := s _ _ j r
  rw [symV] at z
  have f := both z (show le (neg d) (neg d) from refl _)
  exact False.elim (noLt (transV f (asle (Directed.cancel d b))) i)

theorem box (hm : 0<m) (g : Lip R₀ m) (v : Lifts F J R₀ X Y)
    (c : Stair.Boxed F X Y p q) (t : Tagged X T Y) (z : J T Z) (l : Z.L a) (r : Z.U b) :
    Stair.Boxed J X Y (add a (neg (pump m (width p q)))) (add b (pump m (width p q))) := by
  obtain ⟨A,h,e⟩ := v _ _ t z
  intro M W u w
  obtain ⟨B,j,f⟩ := v _ _ u w
  exact ⟨left_test (fun _ _ => cap hm g f e (c _ _ u j) (c _ _ t h)) l,
    right_test (fun _ _ => cap hm g e f (c _ _ t h) (c _ _ u j)) r⟩

theorem Sends.rich (s : Sends F J R₀ X Y) (r : Rich F X Y) : Rich J X Y := by
  intro a b l e u
  obtain ⟨T,A,p,q,j⟩ := r _ _ l e u
  obtain ⟨Z,g,_⟩ := s T A ⟨fun _ h => CutAudit.down T.core (weak (CutAudit.separated X.core h l)) p,
    fun _ h => CutAudit.up T.core (weak (CutAudit.separated Y.core u h)) q⟩ j
  exact ⟨T,Z,p,q,g⟩

theorem integrable (hm : 0<m) (g : Lip R₀ m) (v : Lifts F J R₀ X Y)
    (w : Ready (ordinary F X Y)) : Ready (ordinary J X Y) ↔ Rich J X Y := by
  refine ⟨fun h => (available.mp h.1).2,?_⟩
  intro r
  obtain ⟨o,_,⟨p,q,c⟩,d⟩ := packing_test.mp w
  obtain ⟨x,l,u⟩ := o
  obtain ⟨a,e,t⟩ := X.core.right _ l
  obtain ⟨T,Z,i,j,b⟩ := r _ _ t e u
  obtain ⟨_,m⟩ := Z.left
  obtain ⟨_,n⟩ := Z.right
  have h : Tagged X T Y := ⟨fun _ h => CutAudit.down T.core (weak (CutAudit.separated X.core h t)) i,
    fun _ h => CutAudit.up T.core (weak (CutAudit.separated Y.core u h)) j⟩
  exact sufficient (box hm g v c h b m n) (sparse hm g v d) ⟨x,l,u⟩ r

theorem post (hm : 0<m) (g : Lip R₀ m) (v : Lifts F J R₀ X Y)
    (s : Sends F J R₀ X Y) (w : Ready (ordinary F X Y)) : Ready (ordinary J X Y) :=
  (integrable hm g v w).mpr (s.rich (available.mp w.1).2)

#print axioms unadd
#print axioms strict_add
#print axioms linear_gap
#print axioms cap
#print axioms right_test
#print axioms left_test
#print axioms box
#print axioms Sends.rich
#print axioms integrable
#print axioms post
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin
