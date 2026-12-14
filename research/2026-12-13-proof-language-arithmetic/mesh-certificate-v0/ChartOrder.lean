import ChartFactors
set_option autoImplicit false
namespace ChartOrder
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open CutHost (Point less)
open RelationalTail (Sep)
open MovingWindow (atom)
open CircleSigned (Snap Valid)
open CircleChart (X Y point sq scale0 nonneg)
open SimplePole (mag)
open AdjacentSplice (delta)
open ChartChord (Site Seen SameSite)
open CircleCover (Axis)
open CircleTransition (world At global_snap)
variable {P Q R S : Site} {x y z t u v w : Value} {k n m : Int} {A B T U : Point}


private theorem separate (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have t := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at t
  exact t

private theorem twice_le (hk : 0<k) : k≤2*k := by
  have t := scale hk (show (1:Int)≤2 by decide)
  rw [timesComm _ 1,Int.one_mul,timesComm _ 2] at t
  exact t

theorem apart (e : less A B) :
    ∃ k : Int, 0<k ∧ ∀ x y, Snap k A x → Snap k B y → Sep k x y := by
  obtain ⟨p,u,l⟩ := e
  obtain ⟨q,h,v⟩ := B.core.left _ l
  have r := mulPos p.pos q.pos
  have t : 0<2*(p.d*q.d) := mulPos (positive 1) r
  refine ⟨_,mulPos (positive 1) t,?_⟩
  intro x y a b
  obtain ⟨i,j,w⟩ := (CircleSigned.trim t (twice_le t) a).2.2.2
  obtain ⟨m,n,s⟩ := b.2.2.1
  have z := CutMesh.left r (weak (CutAudit.separated A.core j u))
    (CutMesh.right r (weak (CutAudit.separated B.core v n)) (separate h))
  exact (RelationalTail.split ((RelationalTail.split z x).resolve_left w) y).resolve_right s

theorem detect (hk : 0<k) (a : Snap (2*(2*k)) A x) (b : Snap (2*(2*k)) B y)
    (e : Sep k x y) : less A B := by
  have h : 0<2*k := mulPos (positive 1) hk
  obtain ⟨p,g,r⟩ := (CircleSigned.trim h (twice_le h) a).2.2.1
  obtain ⟨q,w,d⟩ := b.2.2.2
  have f := (RelationalTail.split ((RelationalTail.split e p).resolve_left r) q).resolve_right d
  exact ⟨p,g,CutAudit.down B.core (weak (RelationalTail.pos (mulPos (positive 1) h) f)) w⟩

def Ordered (T U : Point) := less T U ∧ (T.L (atom (-1)) ∨ U.U (atom 1))

private theorem left_end (hk : 0<k) : Snap k (CutHost.rat (atom (-1))) (atom (-1)) :=
  CircleSigned.fix hk (refl _) (show (-1:Int)≤1 by decide)
private theorem right_end (hk : 0<k) : Snap k (CutHost.rat (atom 1)) (atom 1) :=
  CircleSigned.fix hk (show (-1:Int)≤1 by decide) (refl _)

private theorem margin (e : T.L (atom (-1)) ∨ U.U (atom 1)) :
    ∃ m : Int, 0<m ∧ ∀ t u, Snap m T t → Snap m U u →
      Sep m (atom (-1)) t ∨ Sep m u (atom 1) := by
  rcases e with p|p
  · obtain ⟨m,h,w⟩ := apart (CutHost.left.mpr p)
    exact ⟨m,h,fun t _ s _ => .inl (w _ t (left_end h) s)⟩
  obtain ⟨m,h,w⟩ := apart (CutHost.right.mpr p)
  exact ⟨m,h,fun _ u _ s => .inr (w u _ s (right_end h))⟩

private theorem common (h : 0<k) (g : 0<n) : ∃ j : Int, 0<j ∧ k≤j ∧ n≤j := by
  by_cases e : k<n
  · exact ⟨n,g,weak e,refl _⟩
  exact ⟨k,h,refl _,order e⟩

variable {i j : Axis}
theorem positive_of (c : At P.x P.y i T) (d : At Q.x Q.y i U)
    (e : Ordered T U) : Positive P Q := by
  obtain ⟨k,h,f⟩ := apart e.1
  obtain ⟨m,g,p⟩ := margin e.2
  let n := 4*(k*(k*m))
  have hn : 0<n := mulPos (positive 3) (mulPos h (mulPos h g))
  have z := prec hn
  obtain ⟨r,s,a,b⟩ := common h g
  obtain ⟨l,w,q,v⟩ := common s (mulPos (positive 1) (mulPos (positive 7) z))
  obtain ⟨t,tt⟩ := CircleSigned.sample c.1 w
  obtain ⟨u,uu⟩ := CircleSigned.sample d.1 w
  obtain ⟨y₁,y₂⟩ := global_snap z c (CircleSigned.trim (mulPos (positive 1) (mulPos (positive 7) z)) v tt)
  obtain ⟨y₃,y₄⟩ := global_snap z d (CircleSigned.trim (mulPos (positive 1) (mulPos (positive 7) z)) v uu)
  refine ⟨n,hn,_,_,_,_,y₁,y₂,y₃,y₄,(chart i t u).mpr ?_⟩
  exact lift ⟨tt.1,tt.2.1⟩ ⟨uu.1,uu.2.1⟩ h g
    (f _ _ (CircleSigned.trim h (tri a q) tt) (CircleSigned.trim h (tri a q) uu))
    (p _ _ (CircleSigned.trim g (tri b q) tt) (CircleSigned.trim g (tri b q) uu))

theorem ordered_of (c : At P.x P.y i T) (d : At Q.x Q.y i U) (e : Positive P Q) :
    Ordered T U := by
  obtain ⟨k,h,r⟩ := replay e
  have z := prec h
  have b : 0<2*(2*k) := mulPos (positive 1) (mulPos (positive 1) h)
  have g : 0<4*(2*(2*k)) := mulPos (positive 3) b
  have w : 0<2*(4*(2*(2*k))) := mulPos (positive 1) g
  have j (m : Int) (hm : 0<m) : 0<2*(2*m) := mulPos (positive 1) (mulPos (positive 1) hm)
  have f := mulPos (positive 1) (mulPos (positive 7) z)
  obtain ⟨n,l,o,v⟩ := common f (j _ w)
  obtain ⟨t,tt⟩ := CircleSigned.sample c.1 l
  obtain ⟨u,uu⟩ := CircleSigned.sample d.1 l
  obtain ⟨a₁,a₂⟩ := global_snap z c (CircleSigned.trim f o tt)
  obtain ⟨a₃,a₄⟩ := global_snap z d (CircleSigned.trim f o uu)
  obtain ⟨p,q⟩ := recover ⟨tt.1,tt.2.1⟩ ⟨uu.1,uu.2.1⟩ b
      ((chart i t u).mp (r _ _ _ _ a₁ a₂ a₃ a₄))
  have s := tri (twice_le (j _ g)) v
  refine ⟨detect g (CircleSigned.trim (j _ g) s tt) (CircleSigned.trim (j _ g) s uu) p,?_⟩
  rcases q with y|y
  · exact .inl (CutHost.left.mp (detect w (left_end (j _ w)) (CircleSigned.trim (j _ w) v tt) y))
  exact .inr (CutHost.right.mp (detect w (CircleSigned.trim (j _ w) v uu) (right_end (j _ w)) y))

theorem orientation (c : At P.x P.y i T) (d : At Q.x Q.y i U) :
    Positive P Q ↔ Ordered T U :=
  ⟨ordered_of c d,positive_of c d⟩

theorem transition {V W : Point} (a : At P.x P.y i T) (b : At Q.x Q.y i U)
    (c : At P.x P.y j V) (d : At Q.x Q.y j W) : Ordered T U ↔ Ordered V W :=
  (orientation a b).symm.trans (orientation c d)

theorem antipodes : ¬Ordered (CutHost.rat (atom (-1))) (CutHost.rat (atom 1)) :=
  fun h => h.2.elim (noLt (refl _)) (noLt (refl _))

#print axioms apart
#print axioms detect
#print axioms positive_of
#print axioms ordered_of
#print axioms orientation
#print axioms transition
#print axioms antipodes
end ChartOrder
