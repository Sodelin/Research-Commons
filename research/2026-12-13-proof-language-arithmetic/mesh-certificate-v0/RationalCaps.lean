import RationalCore
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open FreeSeam (Block)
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
  

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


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


private theorem zero (l : Value) : add (atom 0) l=l := by
  have ex {r s : Value} (i : r.v=s.v) (j : r.d=s.d) : r=s := by
    cases r;cases s;dsimp only at i j;cases i;cases j;rfl
  apply ex <;> dsimp only [atom,add,AdjacentSplice.plus]
  · rw [zeroTimes,comm,Int.add_zero,timesComm _ 1,Int.one_mul]
  exact Int.one_mul _


private theorem two_le (hk : 0<k) : k≤2*k := by
  have e := rightScale hk (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at e
  exact e

private theorem carry (e : Near k x y) (a : le y z) (b : le z y) : Near k x z :=
  let q : Same y z := anti a b
  ⟨fun r => e.1 (GaugeReplay.carrySep rfl q.symm r),fun r => e.2 (GaugeReplay.carrySep q.symm rfl r)⟩

theorem capped (g : Samples G a b f) (h : Safe a b f) (hk : 0<k)
    (r : Block G a b i p q v) (small : ¬ Sep (k*bound a b f) p q) :
    Near k (atom 0) v := by
  let M := bound a b f
  have bnd : FreeSeam.Box G a b (atom (-M)) (atom M) := by
    intro x w l u d
    obtain ⟨neg,pos⟩ := (bounded h).2 x ⟨l,u⟩
    have e := g.2 x w ⟨l,u⟩ d
    exact ⟨GaugeReplay.carryLe rfl e.symm neg,GaugeReplay.carryLe e.symm rfl pos⟩
  obtain ⟨l,u⟩ := FreeSeam.bound bnd r
  have pq : le p q := by obtain ⟨s,_⟩ := r; exact StepMesh.ordered s
  have zz : Same (atom 0) (area p q (atom 0)) := by
    dsimp only [Same,atom,area]
    rw [zeroTimes,timesComm _ 0,zeroTimes,zeroTimes]
  have hi : delta (atom M) (atom 0) = M := by
    dsimp only [atom,delta]
    rw [timesComm _ 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  have lo : delta (atom 0) (atom (-M)) = M := by
    dsimp only [atom,delta]
    rw [zeroTimes,timesComm _ 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_neg,comm,Int.add_zero]
  constructor
  · intro bad
    exact BoundedSeam.small pq small (show k*delta (atom M) (atom 0) ≤ k*M by rw [hi];exact refl _)
      (GaugeReplay.carrySep zz rfl (CutMesh.right hk u bad))
  intro bad
  exact BoundedSeam.small pq small (show k*delta (atom 0) (atom (-M)) ≤ k*M by rw [lo];exact refl _)
    (GaugeReplay.carrySep rfl zz (CutMesh.left hk l bad))

theorem trim (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (fi : resolution a b f (2*(2*k)) ≤ i)
    (ap : le a p) (qb : le q b) (px : le p x) (yq : le y q)
    (l : ¬Sep (2*(2*k)*bound a b f) p x) (u : ¬Sep (2*(2*k)*bound a b f) y q)
    (r : Block G a b i p q v) : Near k (innerRule a b f (2*(2*k)) x y) v := by
  have h2 := mulPos (positive 1) hk
  have h4 := mulPos (positive 1) h2
  have hi := tri (resolves ab h h4) fi
  by_cases w : x.v*y.d < y.v*x.d
  · obtain ⟨c,d,s,t,e,j⟩ := FreeSeam.divide hi r px (trans (weak w) yq)
    obtain ⟨m,n,bm,bn,z,w'⟩ := FreeSeam.divide hi t (weak w) yq
    have c1 := capped g h h4 s l
    have c2 := capped g h h4 bn u
    have m' := core ab h h4 g fi (trans ap px) w (trans yq qb) bm
    have r' := plus m' c2
    rw [sym _ (atom 0),zero] at r'
    have z' := plus (clip h2 (two_le h2) c1) (carry r' z w')
    rw [zero] at z'
    exact carry z' e j
  rw [innerRule,if_neg w]
  apply clip hk (two_le hk)
  apply capped g h h2 r
  intro bad
  have v := RelationalTail.split bad x
  rw [←slide (2:Int)] at v
  exact v.elim l (fun j => u (CutMesh.left (mulPos h4 (bounded h).1) (order w) j))

#print axioms capped
#print axioms trim
end RationalProgram
