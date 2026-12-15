import SpikeCross
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point)
open WindowSlope (le)
open GridReadout (Tube)
variable {x y p q u v z a b : Value} {k i j m : Int} {n : Nat}
variable {X Y : Point} {F J : Data} {L R S U V W : Family}

-- Comparing differences without subtracting names.
theorem outruns (hk : 0<k) (d : Sep k x y) (g : ¬Sep k u v) :
    le (add v x) (add u y) := by
  apply order
  intro bad
  apply g
  apply (shiftSep u v x k).mp
  rw [symV u x]
  have h := (shiftSep x y u k).mpr d
  rw [symV y u] at h
  exact CutMesh.right hk (weak bad) h

private theorem shuffleV (x p r : Value) : add (add x p) r=add (add x r) p := by
  rw [assoc,assoc,symV p r]

private theorem monotone_right (p : Value) (a : le x y) : le (add x p) (add y p) :=
  both a (refl _)

-- If a tube centre x is legal for L, an arbitrary strict upper test p
-- for the other summand puts a *legal* sum centre at or below x+p.
-- The proof needs only cofinal tied readings, not pointwise synchronization.
theorem raise (hi : 0<i) (s : Ready S) (r : Tied L R S)
    (h : Tube i L x) (t : Upper R p) :
    ∃ a, Tube i S a ∧ le a (add x p) := by
  obtain ⟨a,b,c⟩ := TubeDivision.possible s hi
  by_cases v : a.v*(add x p).d≤(add x p).v*a.d
  · exact ⟨a,⟨b,c⟩,v⟩
  obtain ⟨m,d⟩ := h
  obtain ⟨k,hk,n,g⟩ := t
  obtain ⟨l,w⟩ := s.2 _ hk
  obtain ⟨u,v',z,f,j,y,e⟩ := r (m+(n+l))
  have q := g _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) j)
  have a' := (d _ (lower_cutoff (Nat.le_add_right _ _) f)).1
  have b' := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) y
  refine ⟨add x p,⟨b+l,?_⟩,refl _⟩
  intro t h
  refine ⟨?_,fun bad => (c _ (lower_cutoff (Nat.le_add_right _ _) h)).2
     (CutMesh.right hi (order (fun f => v (weak f))) bad)⟩
  intro bad
  have g' := outruns hk q (w t z (lower_cutoff (Nat.le_add_left _ _) h) b')
  have j' := (shiftSep _ _ v' _).mpr bad
  have o := CutMesh.right hi (transV g' (monotone_right p (asle e))) j'
  rw [shuffleV x p v'] at o
  exact a' ((shiftSep _ _ _ _).mp ((shiftSep _ _ _ _).mp o))

theorem lower (hi : 0<i) (s : Ready S) (r : Tied L R S)
    (h : Tube i L x) (t : Lower R p) :
    ∃ a, Tube i S a ∧ le (add x p) a := by
  obtain ⟨a,b,c⟩ := TubeDivision.possible s hi
  by_cases v : (add x p).v*a.d≤a.v*(add x p).d
  · exact ⟨a,⟨b,c⟩,v⟩
  obtain ⟨m,d⟩ := h
  obtain ⟨k,hk,n,g⟩ := t
  obtain ⟨l,w⟩ := s.2 _ hk
  obtain ⟨u,v',z,f,j,y,e⟩ := r (m+(n+l))
  have q := g _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) j)
  have a' := (d _ (lower_cutoff (Nat.le_add_right _ _) f)).2
  have b' := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) y
  refine ⟨add x p,⟨b+l,?_⟩,refl _⟩
  intro t h
  refine ⟨fun bad => (c _ (lower_cutoff (Nat.le_add_right _ _) h)).1
     (CutMesh.left hi (order (fun f => v (weak f))) bad),?_⟩
  intro bad
  have g' := outruns hk q (w z t b' (lower_cutoff (Nat.le_add_left _ _) h))
  have j' := (shiftSep _ _ v' _).mpr bad
  have o := CutMesh.left hi (transV (monotone_right p (asle e.symm)) g') j'
  rw [shuffleV x p v'] at o
  exact a' ((shiftSep _ _ _ _).mp ((shiftSep _ _ _ _).mp o))

-- A k-gap survives at precision j>k unless the part lost is at
-- least 1/(k*j). No dyadic loss, even at j=k+1.
private theorem pay {D A B : Int} (hk : 0<k) (e : k<j) (d : 0<D)
    (g : D≤k*(A+B)) (p : j*A≤D) : D≤k*j*B := by
  have hi := tri hk (weak e)
  have b := rightScale d (show k+1≤j from e)
  rw [distributeLeft,Int.one_mul] at b
  have q := tri b (scale hi g)
  rw [SignedOrderCore.switch j k,distribute j,distribute k,←slide k j B] at q
  have r := tri q (orderJoin (scale hk p) (refl _))
  have t := orderJoin (refl (-(k*D))) r
  rw [←asc,comm (-(k*D)),inverse,comm 0,Int.add_zero,
      ←asc,comm (-(k*D)),inverse,comm 0,Int.add_zero] at t
  exact t

private theorem triMul (a b c : Int) : a*(b*c)=c*(b*a) := by
  rw [timesComm a,slide,SignedOrderCore.switch b c]

theorem residual (hk : 0<k) (e : k<j) (d : Sep k x y) (p : ¬Sep j x z) :
    Sep (k*j) z y := by
  have r := scale z.pos d
  have c : z.d*(y.v*x.d-x.v*y.d)=
      y.d*(z.v*x.d-x.v*z.d)+x.d*(y.v*z.d-z.v*y.d) := by
    rw [timesSub,timesSub,timesSub,triMul z.d y.v x.d,triMul z.d x.v y.d,triMul y.d z.v x.d]
    exact (PairArithmetic.close _ _ _).symm
  rw [SignedOrderCore.switch z.d k,c] at r
  have q := scale y.pos (order (fun v => p (weak v)))
  rw [SignedOrderCore.switch y.d j,triMul y.d x.d z.d] at q
  have h := pay hk e (mulPos z.pos (mulPos x.pos y.pos)) r q
  rw [SignedOrderCore.switch (k*j) x.d,SignedOrderCore.switch z.d x.d] at h
  exact unscale x.pos h

theorem Dom.close_test (d : Dom R V) (hk : 0<k) :
    ∃ p q, Upper R p ∧ Lower V q ∧ ¬Sep k q p := by
  have e := mulPos (positive 1) hk
  obtain ⟨_,x,p,l,t,b,_⟩ := ClosureTag.exists_estimate (CutHost.value (CleanCut.cut d.lo.1 d.lo.2)) e
  obtain ⟨_,q,y,g,u,c,_⟩ := ClosureTag.exists_estimate (CutHost.value (CleanCut.cut d.hi.1 d.hi.2)) e
  have z : lt x y := (CleanCut.cut d.hi.1 d.hi.2).separated _ _
    (RelationalTail.lower_transfer d.lo.1 d.bound l) u
  refine ⟨p,q,t,g,?_⟩
  intro h
  exact b (CutMesh.left e (weak z) ((RelationalTail.split h y).resolve_left c))

#print axioms outruns
#print axioms raise
#print axioms lower
#print axioms residual
#print axioms Dom.close_test
end Spike.Stack.Twin
