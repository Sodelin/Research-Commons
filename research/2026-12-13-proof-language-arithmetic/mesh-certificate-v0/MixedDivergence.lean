import MixedShift
import BoundedGrid
import OrdinateStock
set_option autoImplicit false
namespace MixedDivergence
open MixedMesh (base mixed stage Read inside)
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
open AdjacentSplice (Same Sat)
open JumpBand (zero one)
open RelationalTail (Sep)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

-- Rational order arithmetic from IntrinsicGauge.
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]


private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)



private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h



private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _


def graph := Sat BoundedGrid.G

-- Two different genuine in-cell choices on the very same subdivision.
def Both (k : Int) (x y : Value) :=
  ∃ g : Grid k x y, ∀ v, v=zero ∨ v=one → ∃ z, Read graph zero one g z ∧
    le z (area x y v) ∧ le (area x y v) z

theorem glue (l : Both k x y) (r : Both k y z) : Both k x z := by
  obtain ⟨g,f⟩ := l
  obtain ⟨h,t⟩ := r
  refine ⟨.join g h,?_⟩
  intro v w
  obtain ⟨_,e,a,b⟩ := f v w
  obtain ⟨_,u,c,d⟩ := t v w
  have m := telescope x y z v
  exact ⟨_,.join e u,trans (both a c) (asle m),trans (asle (show Same _ _ from m.symm)) (both b d)⟩

private theorem leaf (hk : 0<k) (ax : le zero x) (xy : le x y) (yc : le y one)
    (fine : ¬Sep k x y) (h : ∀ v, v=zero ∨ v=one → ∃ t, le x t ∧ le t y ∧ graph t v) :
    Both k x y := by
  refine ⟨.leaf xy fine,?_⟩
  intro v f
  obtain ⟨t,xt,ty,e⟩ := h v f
  exact ⟨_,.leaf (inside hk ax xt ty yc e fine),refl _,refl _⟩

private theorem fromRaw {v : Value} (h : BoundedGrid.G x v) : graph x v := ⟨x,v,h,rfl,rfl⟩

private theorem nil (hk : 0<k) (ax : le zero x) (xy : Same x y) (yc : le y one)
    (h : graph x zero) : Both k x y := by
  have l := asle xy
  have n : ¬Sep k x y := fun bad => noLt (asle (show Same _ _ from xy.symm)) (RelationalTail.pos hk bad)
  refine ⟨.leaf l n,?_⟩
  intro v _
  have z (t : Value) : (area x y t).v=0 := by
    dsimp only [area,AdjacentSplice.delta]
    rw [show x.v*y.d=y.v*x.d from xy,diag,zeroTimes]
  refine ⟨_,.leaf (inside hk ax (refl _) l yc h n),?_,?_⟩ <;>
    unfold le <;> rw [z,z,zeroTimes,zeroTimes] <;> exact refl _

private theorem zr (D : Int) (hd : 0<D) : Same zero ⟨0,D,hd⟩ := by
  change 0*D=0*1
  rw [zeroTimes,zeroTimes]

private theorem on (D : Int) (hd : 0<D) : Same ⟨D,D,hd⟩ one := by
  change D*1=1*D
  exact timesComm _ _

theorem grid (hk : 0<k) : Both k zero one := by
  let D := 2*k+1
  have p : 0<D := tri (mulPos (positive 1) hk) (weak (show 2*k<2*k+1 from refl _))
  have q : k<D := by
    have r := rightScale hk (show (1:Int)≤2 from by decide)
    rw [Int.one_mul] at r
    exact weakStrict r (refl _)
  let node (z : Int) : Value := ⟨z,D,p⟩
  have odd (z : Int) : graph (node z) zero := fromRaw (.inl ⟨⟨k,rfl⟩,rfl⟩)
  have first : Both k zero (node 0) := by
    have rz : graph zero zero := fromRaw (.inl ⟨⟨0,rfl⟩,rfl⟩)
    exact nil hk (refl _) (zr D p) (trans (asle (show Same _ _ from (zr D p).symm)) (weak (positive 0))) rz
  have chain (m : Nat) (e : Int.ofNat m≤D) : Both k zero (node (Int.ofNat m)) := by
    induction m with
    | zero => exact first
    | succ m ih =>
      let z := Int.ofNat m
      have zz : z<z+1 := refl _
      have x0 : le zero (node z) := by
        change 0*D≤z*1
        rw [zeroTimes,timesComm z,Int.one_mul]
        exact Int.ofNat_nonneg _
      have xy : le (node z) (node (z+1)) := rightScale p (weak zz)
      have yc : le (node (z+1)) one := by
        change (z+1)*1≤1*D
        rw [timesComm _ 1,Int.one_mul,Int.one_mul]
        exact e
      have fine : ¬Sep k (node z) (node (z+1)) := by
        change ¬ D*D≤k*((z+1)*D-z*D)
        rw [←subTimes,comm z,Int.sub_eq_add_neg,asc,inverse,Int.add_zero,Int.one_mul,timesComm k]
        exact fun h => noLt (unscale p h) q
      apply glue (ih (tri (weak zz) e))
      apply leaf hk x0 xy yc fine
      rintro v (rfl|rfl)
      · exact ⟨_,refl _,xy,odd z⟩
      let mid : Value := ⟨2*z+1,2*D,mulPos (positive 1) p⟩
      have xm : le (node z) mid := by
        change z*(2*D) ≤ (2*z+1)*D
        rw [switch z 2,←slide]
        exact rightScale p (weak (show 2*z<2*z+1 from refl _))
      have my : le mid (node (z+1)) := by
        change (2*z+1)*D ≤ (z+1)*(2*D)
        rw [switch (z+1) 2,←slide,distribute 2 z 1,timesComm 2 1,Int.one_mul]
        exact rightScale p (orderJoin (refl _) (show (1:Int)≤2 from by decide))
      exact ⟨mid,xm,my,fromRaw (.inr ⟨⟨z,D,rfl,rfl⟩,rfl⟩)⟩
  obtain ⟨n,en⟩ := oneRep p
  have a : Both k zero (node D) := by
    have a := chain (n+1) (show Int.ofNat (n+1)≤D from by rw [en];exact refl _)
    rw [←en] at a
    exact a
  exact glue a (nil hk (trans (show le zero one from weak (positive 0)) (asle (show Same _ _ from (on D p).symm))) (on D p) (refl _) (odd D))

#print axioms glue
#print axioms grid

private theorem even (x y : Int) : 2*x ≠ 2*y+1 := by
  intro e
  by_cases h : y<x
  · have t := scale (positive 1) (show y+1≤x from h)
    change 2*(y+1) ≤ 2*x at t
    rw [e,distribute,timesComm 2 1,Int.one_mul] at t
    change 2*y+(1+1) ≤ 2*y+1 at t
    rw [←asc] at t
    exact noLt (refl _) t
  have t : 2*x ≤ 2*y := scale (positive 1) (order h)
  rw [e] at t
  exact noLt (refl _) t

private theorem noMix (h : Same x y) (p : ∃ b : Int, x.d=2*b+1)
    (q : ∃ a b : Int, y.v=2*a+1 ∧ y.d=2*b) : False := by
  obtain ⟨d,hd⟩ := p
  obtain ⟨i,j,u,v⟩ := q
  unfold Same at h
  rw [hd,v,switch x.v 2,u,distributeLeft _ _ (2*d+1),Int.one_mul,slide 2 i,←asc,←distribute] at h
  exact even _ _ h

private theorem tr (p : Same x y) (q : Same y z) : Same x z :=
  anti (trans (asle p) (asle q))
    (trans (asle (show Same _ _ from q.symm)) (asle (show Same _ _ from p.symm)))

private theorem parity (x : Int) : (∃ a, x=2*a) ∨ (∃ a, x=2*a+1) := by
  obtain ⟨h,g⟩ := OrdinateStock.signedBand x 2 (positive 1)
  by_cases t : 2*(x/2)<x
  · refine .inr ⟨x/2,anti ?_ t⟩
    rw [distribute 2 (x/2),timesComm 2 1,Int.one_mul] at g
    by_cases q : 2*(x/2)+1<x
    · change 2*(x/2)+1+1≤x at q
      rw [asc] at q
      exact False.elim (noLt q g)
    exact order q
  exact .inl ⟨x/2,anti (order t) h⟩

theorem full (x : Value) : ∃ y, graph x y := by
  have aux (n : Nat) (z : Value) (e : z.d≤Int.ofNat n) : ∃ y, graph z y := by
    induction n generalizing z with
    | zero => exact False.elim (noLt e z.pos)
    | succ n ih =>
      rcases parity z.d with ⟨d,hd⟩|h
      · rcases parity z.v with ⟨a,ha⟩|⟨a,ha⟩
        · have dp : 0<d := reflectPos (positive 1) (show 0<2*d from hd ▸ z.pos)
          have f : d<2*d := by
            change d<(1+1)*d
            rw [distributeLeft,Int.one_mul]
            have u := orderJoin (refl d) dp
            change d+1≤d+d at u
            exact u
          have le' : d ≤ Int.ofNat n := by
            have g : d+1≤Int.ofNat n+1 := tri f (show 2*d≤Int.ofNat n+1 from hd ▸ e)
            by_cases b : Int.ofNat n<d
            · exact False.elim (noLt (tri g b) (refl _))
            exact order b
          obtain ⟨y,u,v,h,t,o⟩ := ih ⟨a,d,dp⟩ le'
          have eq : Same ⟨a,d,dp⟩ z := by
            change a*z.d=z.v*d
            rw [hd,ha,switch a 2,slide]
          exact ⟨y,u,v,h,tr t eq,o⟩
        exact ⟨one,fromRaw (.inr ⟨⟨a,d,ha,hd⟩,rfl⟩)⟩
      exact ⟨zero,fromRaw (.inl ⟨h,rfl⟩)⟩
  obtain ⟨m,g⟩ := oneRep x.pos
  exact aux (m+1) x (by rw [g];exact refl _)

#print axioms full

theorem unique (p : graph x l) (q : graph y u) (e : Same x y) : Same l u := by
  obtain ⟨a,v,f,ax,vl⟩ := p
  obtain ⟨b,w,g,by',wu⟩ := q
  have t := tr (tr ax e) (show Same _ _ from by'.symm)
  apply tr (show Same _ _ from vl.symm)
  apply tr _ wu
  rcases f with ⟨d,m⟩|⟨d,m⟩ <;> rcases g with ⟨r,n⟩|⟨r,n⟩
  · unfold Same; rw [m,n,zeroTimes,zeroTimes]
  · exact False.elim (noMix t d r)
  · exact False.elim (noMix (show Same _ _ from t.symm) r d)
  unfold Same; rw [m,n,timesComm]

theorem binary (p : graph x l) : Same l zero ∨ Same l one := by
  obtain ⟨a,v,f,_,vl⟩ := p
  rcases f with ⟨_,m⟩|⟨_,m⟩
  · apply Or.inl
    apply tr (show Same _ _ from vl.symm)
    change v.v*1=0*v.d
    rw [m,zeroTimes,zeroTimes]
  apply Or.inr
  apply tr (show Same _ _ from vl.symm)
  change v.v*1=1*v.d
  rw [m,timesComm]

theorem failure : Supply (base graph zero one) ∧ ¬Cauchy (base graph zero one) := by
  constructor
  · intro n
    obtain ⟨g,h⟩ := grid (k:=stage n) (positive n)
    obtain ⟨z,r,_⟩ := h zero (.inl rfl)
    exact ⟨z,n,Nat.le_refl _,g,r⟩
  intro c
  obtain ⟨n,f⟩ := c 1 (positive 0)
  obtain ⟨g,h⟩ := grid (k:=stage n) (positive n)
  obtain ⟨z,r,zl,_⟩ := h zero (.inl rfl)
  obtain ⟨w,t,_,wu⟩ := h one (.inr rfl)
  have gap : Sep 1 (area zero one zero) (area zero one one) := by
    unfold RelationalTail.Sep; decide
  exact f w z ⟨n,Nat.le_refl _,g,t⟩ ⟨n,Nat.le_refl _,g,r⟩
    (CutMesh.left (positive 0) zl (CutMesh.right (positive 0) wu gap))

theorem every_shift (F : Step zero one) :
    Supply (mixed graph F) ∧ ¬Cauchy (mixed graph F) ∧ ¬CutShape.IsCut (mixed graph F) ∧
    ∀ p, (Lower (mixed graph F) (add p (total F)) ↔ Lower (base graph zero one) p) ∧
      (Upper (mixed graph F) (add p (total F)) ↔ Upper (base graph zero one) p) := by
  have n : ¬Cauchy (mixed graph F) := fun h => failure.2 (MixedCriterion.cancel h)
  exact ⟨MixedCriterion.supplied.mpr (MixedCriterion.support failure.1),n,
    fun h => n (MixedCriterion.law h),MixedShift.strict graph F⟩

#print axioms unique
#print axioms binary
#print axioms failure
#print axioms every_shift
end MixedDivergence
