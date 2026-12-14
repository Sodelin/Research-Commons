import AccumulationFTC
import NamedOrientation
set_option autoImplicit false
namespace SignedBase
open ModulusZone RelationalTail SignedOrderCore PairArithmetic
open EndpointMotion (add)
open OrderedNames (Available)
open NamedOrientation (backward)
open SortedMovingCut (name)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open MovingWindow (Regular)
open OrientedCut (reverse)

variable {H J L R W : Family}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

theorem reflect (e : Below H J) : Below (reverse J) (reverse H) := by
  intro k p
  obtain ⟨n,t⟩ := e k p
  refine ⟨n,?_⟩
  intro x y u v bad
  obtain ⟨a,ha,rfl⟩ := OrientedCut.late.mp u
  obtain ⟨b,hb,rfl⟩ := OrientedCut.late.mp v
  exact t b a hb ha (OrientedCut.reflected.mp bad)

theorem congr (e : Agree H J) : Agree (reverse H) (reverse J) :=
  ⟨reflect e.2,reflect e.1⟩

-- (-R) - (-W) = W - R for every independently late pair.
theorem flip {n : Nat} {z : Value} :
    Late (difference (reverse R) (reverse W)) n z ↔ Late (difference W R) n z := by
  constructor
  · intro h
    obtain ⟨x,y,hx,hy,rfl⟩ := PrimitiveIncrement.late.mp h
    obtain ⟨a,p,rfl⟩ := OrientedCut.late.mp hx
    obtain ⟨b,q,rfl⟩ := OrientedCut.late.mp hy
    rw [OrientedCut.involution]
    exact PrimitiveIncrement.late.mpr ⟨b,a,q,p,sym _ _⟩
  · intro h
    obtain ⟨x,y,hx,hy,rfl⟩ := PrimitiveIncrement.late.mp h
    apply PrimitiveIncrement.late.mpr
    refine ⟨_,_,OrientedCut.late.mpr ⟨_,hy,rfl⟩,OrientedCut.late.mpr ⟨_,hx,rfl⟩,?_⟩
    rw [OrientedCut.involution,sym]

private theorem right_exact (h : MovingSeam.Exact L R W)
    (cl : Cauchy L) (cr : Cauchy R) (cw : Cauchy W) :
    Supply (difference (reverse R) (reverse W)) ∧ Supply L ∧
    Agree (difference (reverse R) (reverse W)) L := by
  have alt : MovingSeam.Exact R L W := by
    intro n
    obtain ⟨x,y,l,r,w⟩ := h n
    exact ⟨y,x,r,l,by rw [sym];exact w⟩
  obtain ⟨s,t,l,r⟩ := PrimitiveIncrement.exact_increment alt cr cl cw
  refine ⟨fun n => let ⟨x,z⟩ := s n; ⟨x,flip.mpr z⟩,t,?_,?_⟩
  · intro k hk
    obtain ⟨n,g⟩ := l k hk
    exact ⟨n,fun x y a b => g _ _ (flip.mp a) b⟩
  · intro k hk
    obtain ⟨n,g⟩ := r k hk
    exact ⟨n,fun x y a b => g _ _ a (flip.mp b)⟩

private theorem cross_exact (h : MovingSeam.Exact L R W)
    (cl : Cauchy L) (cr : Cauchy R) (cw : Cauchy W) :
    Supply (difference R (reverse L)) ∧ Supply W ∧ Agree (difference R (reverse L)) W := by
  have sl : Supply L := fun n => let ⟨x,_,p,_,_⟩ := h n; ⟨x,p⟩
  have sr : Supply R := fun n => let ⟨_,y,_,p,_⟩ := h n; ⟨y,p⟩
  have sw : Supply W := fun n => let ⟨_,_,_,_,p⟩ := h n; ⟨_,p⟩
  have s := PrimitiveIncrement.supply sr (OrientedCut.supply sl)
  have c : Cauchy (difference R (reverse L)) :=
    PrimitiveIncrement.below cr (OrientedCut.cauchy cl)
  refine ⟨s,sw,(same_iff s sw c cw).mpr (JoinAudit.exact_enough s sw c cw ?_)⟩
  intro n
  obtain ⟨x,y,l,r,w⟩ := h n
  refine ⟨add x y,add x y,PrimitiveIncrement.late.mpr ?_,w,rfl⟩
  refine ⟨_,_,r,OrientedCut.late.mpr ⟨_,l,rfl⟩,?_⟩
  rw [OrientedCut.involution,sym]

variable {D : Value → Prop} {G : Value → Value → Prop} {M : Int} {O A B : Family}

theorem right (r : Regular D G M) (hm : 0<M)
    (so : Available D O) (sa : Available D A) (sb : Available D B)
    (co : Cauchy O) (ca : Cauchy A) (cb : Cauchy B) (ab : Below A B) (bo : Below B O) :
    Agree (difference (backward D G O B) (backward D G O A)) (name D G A B) := by
  obtain ⟨L,R,W,h,l,t,w,i,j,k⟩ := MovingSeam.transfer r hm sa sb so ca cb co ab bo
  obtain ⟨s,u,e⟩ := right_exact h l t w
  exact NamedGraph.trans u (NamedGraph.trans s (PrimitiveIncrement.congr (congr j) (congr k)) e)
    ⟨i.2,i.1⟩

theorem straddle (r : Regular D G M) (hm : 0<M)
    (so : Available D O) (sa : Available D A) (sb : Available D B)
    (co : Cauchy O) (ca : Cauchy A) (cb : Cauchy B) (ao : Below A O) (ob : Below O B) :
    Agree (difference (name D G O B) (backward D G O A)) (name D G A B) := by
  obtain ⟨L,R,W,h,l,t,w,i,j,k⟩ := MovingSeam.transfer r hm sa so sb ca co cb ao ob
  obtain ⟨s,u,e⟩ := cross_exact h l t w
  exact NamedGraph.trans u (NamedGraph.trans s (PrimitiveIncrement.congr j (congr i)) e)
    ⟨k.2,k.1⟩

-- The basepoint can move between the three cases as the pair varies.
-- This is an order certificate, not a decision procedure on real names.
inductive Faces (D : Value → Prop) (G : Value → Value → Prop) (O A B : Family) :
    Family → Family → Prop where
  | left (oa : Below O A) : Faces D G O A B (name D G O A) (name D G O B)
  | middle (ao : Below A O) (ob : Below O B) :
      Faces D G O A B (backward D G O A) (name D G O B)
  | right (bo : Below B O) :
      Faces D G O A B (backward D G O A) (backward D G O B)

theorem increment (r : Regular D G M) (hm : 0<M)
    (so : Available D O) (sa : Available D A) (sb : Available D B)
    (co : Cauchy O) (ca : Cauchy A) (cb : Cauchy B) (ab : Below A B)
    (f : Faces D G O A B H J) :
    Agree (difference J H) (name D G A B) := by
  cases f with
  | left oa => exact PrimitiveIncrement.increment r hm so sa sb co ca cb oa ab
  | middle ao ob => exact straddle r hm so sa sb co ca cb ao ob
  | right bo => exact right r hm so sa sb co ca cb ab bo

open NamedSlope (Quotients)

theorem derivative {P Q U V : Nat → Family} {X Y : Family}
    (r : Regular D G M) (hm : 0<M)
    (trap : NamedSlope.Trap G X Y) (sy : Supply Y) (cy : Cauchy Y)
    (so : Available D O) (co : Cauchy O)
    (faces : ∀ n, Faces D G O (P n) (Q n) (U n) (V n))
    (positive : ∀ n, NamedFTC.Positive D (P n) (Q n))
    (a : NamedFTC.Tends P X) (b : NamedFTC.Tends Q X) :
    (∀ n, Agree (WidthCancel.scaled (P n) (Q n) (Quotients D G (P n) (Q n)))
      (difference (V n) (U n))) ∧
    (∀ n, CutShape.IsCut (Quotients D G (P n) (Q n))) ∧
    NamedFTC.Tends (fun n => Quotients D G (P n) (Q n)) Y := by
  obtain ⟨fixed,limit⟩ := NamedFTC.derivative r hm trap sy cy positive a b
  refine ⟨?_,fun n => (fixed n).1,limit⟩
  intro n
  obtain ⟨⟨sa,ca⟩,⟨sb,cb⟩,p,h,j⟩ := positive n
  have e := increment r hm so sa sb co ca cb (NamedRate.below_sep h j) (faces n)
  exact NamedGraph.trans (SortedMovingCut.supply r sa sb)
    (fixed n).2.2.2.1 ⟨e.2,e.1⟩

#print axioms increment
#print axioms derivative
#print axioms reflect
#print axioms congr
#print axioms flip
#print axioms right
#print axioms straddle
end SignedBase
