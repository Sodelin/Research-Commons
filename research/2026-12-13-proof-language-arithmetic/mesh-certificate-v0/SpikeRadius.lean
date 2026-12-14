import SpikeUnion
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

-- A closed distance receipt requires only cofinal paired approximants.
-- Two such receipts may use unrelated readings at the common point.
def Radius (X Y : Point) (d : Value) :=
  ∀ n, ∃ x y, Late (guess X) n x ∧ Late (guess Y) n y ∧ Pad x y d

theorem reverse_radius (h : Radius X Y d) : Radius Y X d := by
  intro n
  obtain ⟨x,y,a,b,c,f⟩ := h n
  exact ⟨y,x,b,a,f,c⟩

theorem corner (h : Radius X Y d) (g : Radius Y Z e)
    (l : X.L p) (r : Z.U q) : le p (add q (add d e)) := by
  rw [symV d e,←assoc]
  apply order
  intro bad
  let k := (add (add q e) d).d*p.d
  have hk : 0<k := mulPos (add (add q e) d).pos p.pos
  have gap' : Sep k (add (add q e) d) p := by
    have i := scale hk (show 1≤p.v*(add (add q e) d).d-(add (add q e) d).v*p.d
      from (gap _ _).mp bad)
    rw [timesComm _ 1,Int.one_mul] at i
    exact i
  obtain ⟨a,i⟩ := RealGrid.left l
  obtain ⟨b,j⟩ := RealGrid.right r
  obtain ⟨m,f⟩ := (RealGrid.ready Y).2 _ hk
  obtain ⟨x,y,x',y',u,_⟩ := h (a+m)
  obtain ⟨t,z,t',z',v,_⟩ := g (b+m)
  have py := transV (weak (i _ (lower_cutoff (Nat.le_add_right _ _) x'))) u
  have tq := transV v (both (weak (j _ (lower_cutoff (Nat.le_add_right _ _) z'))) (refl _))
  apply f y t (lower_cutoff (Nat.le_add_left _ _) y') (lower_cutoff (Nat.le_add_left _ _) t')
  exact (shiftSep t y d k).mp (CutMesh.left hk (both tq (refl _))
    (CutMesh.right hk py gap'))

theorem rightward (x : Value) (h : le (atom 0) d) : le x (add x d) := by
  have i := monotone x h
  rw [symV _ (atom 0),ze] at i
  exact i

theorem fit (f : ∀ p q, Y.L p → X.U q → le p (add q d))
    (u : le (atom 0) d)
    (l : X.L a) (r : X.U b) (e : ¬Sep (stage n) a b)
    (p : Y.L x) (q : Y.U y) (g : ¬Sep (stage n) x y)
    (ax : le a x) :
    ∃ v w, Late (guess X) n v ∧ Late (guess Y) n w ∧ Pad v w d := by
  have yw : Late (guess Y) n x := ⟨n,Nat.le_refl _,x,y,p,q,g,refl _,
     weak (CutAudit.separated Y.core p q)⟩
  by_cases t : b.v*x.d<x.v*b.d
  · exact ⟨b,x,⟨n,Nat.le_refl _,a,b,l,r,e,weak (CutAudit.separated X.core l r),refl _⟩,yw,
      transV (weak t) (rightward _ u),f _ _ p r⟩
  exact ⟨x,x,⟨n,Nat.le_refl _,a,b,l,r,e,ax,order t⟩,yw,rightward _ u,rightward _ u⟩

theorem from_corners (u : le (atom 0) d)
    (f : ∀ p q, X.L p → Y.U q → le p (add q d))
    (g : ∀ p q, Y.L p → X.U q → le p (add q d)) : Radius X Y d := by
  intro n
  obtain ⟨_,a,b,l,r,e,_⟩ := ClosureTag.exists_estimate X (positive n)
  obtain ⟨_,x,y,p,q,h,_⟩ := ClosureTag.exists_estimate Y (positive n)
  by_cases t : a.v*x.d<x.v*a.d
  · exact fit g u l r e p q h (weak t)
  obtain ⟨v,w,c,d,i,j⟩ := fit f u p q h l r e (order t)
  exact ⟨w,v,d,c,j,i⟩


theorem radius_nn (h : Radius X Y d) : le (atom 0) d := by
  obtain ⟨x,y,_,_,i,j⟩ := h 0
  obtain ⟨z,u⟩ : ∃ z, le z (add z d) := by
    by_cases p : x.v*y.d<y.v*x.d
    · exact ⟨x,transV (weak p) j⟩
    exact ⟨y,transV (order p) i⟩
  apply order
  intro p
  let k := d.d*(atom 0).d
  have hk : 0<k := mulPos d.pos (atom 0).pos
  have i := scale hk (show 1≤(atom 0).v*d.d-d.v*(atom 0).d from (gap _ _).mp p)
  rw [timesComm _ 1,Int.one_mul] at i
  have b := RelationalTail.pos hk ((shiftSep d (atom 0) z k).mpr i)
  rw [ze,symV d z] at b
  exact noLt u b

theorem triangle (h : Radius X Y d) (g : Radius Y Z e) :
    Radius X Z (add d e) := by
  have u := both (radius_nn h) (radius_nn g)
  rw [ze] at u
  apply from_corners u (fun _ _ => corner h g)
  rw [symV d e]
  exact fun _ _ => corner (reverse_radius g) (reverse_radius h)

#print axioms reverse_radius
#print axioms corner
#print axioms fit
#print axioms from_corners
#print axioms radius_nn
#print axioms triangle
end Spike.Stack
