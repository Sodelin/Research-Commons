import SegmentCell
set_option autoImplicit false
namespace SegmentFTC
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector Plane)
open PlanarAlgebra (EqV mul pack A B D R I)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (area le)
open GaugeReplay (carryAdd carryArea)
open RelationalTail (Family Sep Lower Upper)
open MovingWindow (Near atom)
open RationalDensity (Graph Dense Uniform values)
open NamedContinuity (Center)
open GaugeBar (Bar)
open CutAudit (lt)
variable {x y a b z w t : Value} {s k m : Int} {p v h : Vector}


private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩
  

private theorem atomBound (z : Value) :
    ∃ M, (0:Int)<M ∧ le (atom (-M)) z ∧ le z (atom M) := by
  have h : ∃ M, (0:Int)<M ∧ -M≤z.v ∧ z.v≤M := by
    by_cases n : 0<z.v
    · have e := negOrder (weak n)
      rw [Int.neg_zero] at e
      exact ⟨_,n,tri e (weak n),refl _⟩
    by_cases d : 0< -z.v
    · exact ⟨_,d,by rw [Int.neg_neg];exact refl _,tri (order n) (weak d)⟩
    have u := negOrder (order d)
    rw [Int.neg_zero,Int.neg_neg] at u
    exact ⟨1,positive 0,tri (show (-1:Int)≤0 by decide) u,tri (order n) (weak (positive 0))⟩
  obtain ⟨M,p,s,t⟩ := h
  have e := scale p (show 1≤z.d from z.pos)
  rw [timesComm _ 1,Int.one_mul] at e
  have r := negOrder e
  rw [timesComm M z.d,←timesNeg,timesComm] at r
  refine ⟨M,p,?_⟩
  dsimp only [le,atom]
  rw [timesComm z.v 1,Int.one_mul]
  exact ⟨tri r s,tri t e⟩



private theorem plus (e : Near (2*k) x y) (f : Near (2*k) z w) :
    Near k (add x z) (add y w) := by
  have step {a b c d : Value} (s : ¬Sep (2*k) a b) (t : ¬Sep (2*k) c d) :
      ¬Sep k (add a c) (add b d) := by
    intro bad
    rcases RelationalTail.split bad (add b c) with g|g
    · exact s ((shiftSep _ _ _ _).mp g)
    rw [sym b c,sym b d] at g
    exact t ((shiftSep _ _ _ _).mp g)
  exact ⟨step e.1 f.1,step e.2 f.2⟩

private theorem clip (hk : 0<k) (e : k≤m) (g : Near m x y) : Near k x y := by
  have t {a b : Value} (r : Sep k a b) : Sep m a b :=
    tri r (rightScale ((gap _ _).mp (RelationalTail.pos hk r)) e)
  exact ⟨fun r => g.1 (t r),fun r => g.2 (t r)⟩

private theorem joint {j : Int} (hk : 0<k) (hj : 0<j) :
    ∃ m : Int, 0<m ∧ k≤m ∧ j≤m := by
  have u := orderJoin (refl k) (weak hj)
  rw [Int.add_zero] at u
  have v := orderJoin (refl j) (weak hk)
  rw [Int.add_zero,comm j] at v
  exact ⟨_,tri hk u,u,v⟩

private theorem eqle (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e]
  exact refl _

private theorem rebase (hk : 0<k) (e : Same x y) (f : Same z w) (g : Near k y w) : Near k x z :=
  ⟨fun r => g.1 (CutMesh.left hk (eqle e.symm) (CutMesh.right hk (eqle f) r)),
    fun r => g.2 (CutMesh.left hk (eqle f.symm) (CutMesh.right hk (eqle e) r))⟩

abbrev Field := Vector → Vector → Prop
def proj (F : Field) (p v : Vector) (r : Vector → Value) : Graph :=
  fun t y => ∃ h, F (along p v t) h ∧ y=r h

def Hits (F : Field) (p v : Vector) (a b : Value) :=
  ∀ t i j, le a t → le t b → lt i t → lt t j →
    ∃ x h, le a x ∧ le x b ∧ lt i x ∧ lt x j ∧ F (along p v x) h

variable {F : Field}
theorem dense (d : Hits F p v a b) (r : Vector → Value) : Dense (proj F p v r) a b := by
  intro t i j at' tb it tj
  obtain ⟨x,h',ax,xb,ix,xj,e⟩ := d t i j at' tb it tj
  exact ⟨x,_,ax,xb,ix,xj,h',e,rfl⟩

theorem uniform (f : Uniform (proj F p v Prod.fst) a b)
    (g : Uniform (proj F p v Prod.snd) a b)
    (c d : Value) (r : Vector → Value) (e : ∀ h, Same (r h) (linear c d h)) :
    Uniform (proj F p v r) a b := by
  intro k hk
  have hp := mulPos (positive 1) hk
  obtain ⟨i,hi,ci⟩ := atomBound c
  obtain ⟨j,hj,dj⟩ := atomBound d
  obtain ⟨m,hm,u⟩ := f _ (mulPos hp hi)
  obtain ⟨n,hn,w⟩ := g _ (mulPos hp hj)
  obtain ⟨q,hq,mq,nq⟩ := joint hm hn
  refine ⟨q,hq,?_⟩
  rintro x y _ _ ax xb ay yb ⟨h,s,rfl⟩ ⟨z,t,rfl⟩ near
  have l := u x y h.1 z.1 ax xb ay yb ⟨h,s,rfl⟩ ⟨z,t,rfl⟩ (clip hm mq near)
  have b' := w x y h.2 z.2 ax xb ay yb ⟨h,s,rfl⟩ ⟨z,t,rfl⟩ (clip hn nq near)
  exact rebase hk (e h) (e z) (plus
    (RateContinuity.pull hp (RealLinear.slope _ _ _) ci l)
    (RateContinuity.pull hp (RealLinear.slope _ _ _) dj b'))

#print axioms dense
#print axioms uniform

def real (s : Int) (v h : Vector) := (PlanarAlgebra.mul s h v).1
def imag (s : Int) (v h : Vector) := (PlanarAlgebra.mul s h v).2

def density (s : Int) (F : Field) (p v : Vector) (a b : Value) (X : Family) : Plane :=
  (values (proj F p v (real s v)) a b (Lower X) (Upper X),
   values (proj F p v (imag s v)) a b (Lower X) (Upper X))

-- All weights are produced from field values and the signed tangent,
-- not supplied independently. No invertibility of v is needed.
theorem regular (s : Int) (f : Uniform (proj F p v Prod.fst) a b)
    (g : Uniform (proj F p v Prod.snd) a b) :
    Uniform (proj F p v (real s v)) a b ∧ Uniform (proj F p v (imag s v)) a b :=
  ⟨uniform f g v.1 (RealLinear.mul (atom s) v.2) _ (fun h => (coordinates s h v).1),
   uniform f g v.2 v.1 _ (fun h => (coordinates s h v).2)⟩

def accumulation (s : Int) (ab : lt a b) (bar : Bar a b) (d : Hits F p v a b)
    (f : Uniform (proj F p v Prod.fst) a b) (g : Uniform (proj F p v Prod.snd) a b)
    (X : Family) : Plane :=
  (IntrinsicReal.acc (RationalDensity.frame ab bar (dense d (real s v))
     (RationalDensity.thin (weak ab) (dense d _) (regular s f g).1)) X,
   IntrinsicReal.acc (RationalDensity.frame ab bar (dense d (imag s v))
     (RationalDensity.thin (weak ab) (dense d _) (regular s f g).2)) X)

theorem forward (s : Int) (ab : lt a b) (bar : Bar a b) (d : Hits F p v a b)
    (f : Uniform (proj F p v Prod.fst) a b) (g : Uniform (proj F p v Prod.snd) a b)
    {X : Family} (cx : Center a b X) :
    PlanarFTC.Differentiates a b (accumulation s ab bar d f g) X (density s F p v a b X) :=
  PlanarFTC.uniform_forward ab bar (dense d _) (regular s f g).1 (dense d _) (regular s f g).2 cx

open NamedGraph (Agree constant)
open CutHost (rat)
theorem at_sample (s : Int) (ab : le a b) (d : Hits F p v a b)
    (f : Uniform (proj F p v Prod.fst) a b) (g : Uniform (proj F p v Prod.snd) a b)
    (at' : le a t) (tb : le t b) (e : F (along p v t) h) :
    Agree (values (proj F p v (real s v)) a b (rat t).L (rat t).U)
      (constant (PlanarAlgebra.mul s h v).1) ∧
    Agree (values (proj F p v (imag s v)) a b (rat t).L (rat t).U)
      (constant (PlanarAlgebra.mul s h v).2) :=
  ⟨(RationalDensity.rational ab (dense d _) (RationalDensity.thin ab (dense d _)
      (regular s f g).1) at' tb ⟨h,e,rfl⟩).2,
   (RationalDensity.rational ab (dense d _) (RationalDensity.thin ab (dense d _)
      (regular s f g).2) at' tb ⟨h,e,rfl⟩).2⟩
#print axioms regular
#print axioms forward
#print axioms at_sample
end SegmentFTC
