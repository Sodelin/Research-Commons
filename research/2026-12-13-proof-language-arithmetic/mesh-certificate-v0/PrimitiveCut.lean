import PrimitiveRate
set_option autoImplicit false
namespace PrimitiveCut
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open AnchoredMean (Up)
open WindowSlope (area le)
open CutAudit (lt Core)
open NamedGraph (constant Agree)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same delta)
open ReverseLocal (atPoint)
open PrimitiveRate (formed)
open MovingWindow (atom)
variable {X Y F G : Family} {l u x y z a b : Value} {k m : Int}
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

private theorem trans (p : le x y) (q : le y z) : le x z := by
  have f := scale z.pos p
  have g := scale x.pos q
  apply unscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem bounded (s : Supply F) (c : Cauchy F) :
    ∃ K : Int, 0<K ∧ ∃ n, ∀ t, Late F n t → le (atom (-K)) t ∧ le t (atom K) := by
  obtain ⟨⟨p,k,h,i,f⟩,⟨q,j,e,m,g⟩⟩ := CleanCut.inhabited s c
  obtain ⟨r,hr,a,_⟩ := atomBound p
  obtain ⟨t,ht,_,b⟩ := atomBound q
  have r1 : r≤r+t := by
    have z := orderJoin (refl r) (weak ht)
    rw [Int.add_zero] at z
    exact z
  have t1 : t≤r+t := by
    have z := orderJoin (refl t) (weak hr)
    rw [Int.add_zero,comm t] at z
    exact z
  have l : le (atom (-(r+t))) (atom (-r)) := rightScale (positive 0) (negOrder r1)
  have u : le (atom t) (atom (r+t)) := rightScale (positive 0) t1
  refine ⟨r+t,tri hr r1,i+m,?_⟩
  intro z hz
  exact ⟨trans (trans l a) (weak (RelationalTail.pos h (f _ (lower_cutoff (Nat.le_add_right _ _) hz)))),
    trans (weak (RelationalTail.pos e (g _ (lower_cutoff (Nat.le_add_left _ _) hz)))) (trans b u)⟩

private theorem ratio (hm : 0<m) (hk : 0<k) (s : Sep m x y)
    (p : le (atom (-k)) (area x y z) ∧ le (area x y z) (atom k)) :
    le (atom (-(k*m))) z ∧ le z (atom (k*m)) := by
  have d : 0<delta y x := (gap _ _).mp (RelationalTail.pos hm s)
  have t := scale hk (rightScale z.pos s)
  change k*(x.d*y.d*z.d) ≤ k*(m*delta y x*z.d) at t
  rw [timesComm x.d y.d,←slide k (m*_ ),←slide k m,timesComm (k*m),slide (delta y x)] at t
  obtain ⟨a,b⟩ := p
  dsimp only [le,area,atom] at a b ⊢
  rw [timesComm _ 1,Int.one_mul] at a b ⊢
  have n := negOrder t
  rw [←timesNeg (delta y x),timesComm k (y.d*x.d*z.d),←timesNeg _ k,timesComm _ (-k),timesComm (k*m),←timesNeg _ (k*m),timesComm z.d] at n
  exact ⟨unscale d (tri n a),unscale d (tri b t)⟩

#print axioms bounded
#print axioms ratio
private theorem tight {F H : Family} (g : Agree F H) (hk : 0<k) :
    ∃ n, ∀ x y, Late F n x → Late H n y → MovingWindow.Near k x y := by
  obtain ⟨i,u⟩ := g.1 k hk
  obtain ⟨j,v⟩ := g.2 k hk
  exact ⟨i+j,fun x y a b => ⟨v y x (lower_cutoff (Nat.le_add_left _ _) b)
    (lower_cutoff (Nat.le_add_left _ _) a),u x y (lower_cutoff (Nat.le_add_right _ _) a)
    (lower_cutoff (Nat.le_add_right _ _) b)⟩⟩

private theorem liftSep {u v : Value} (hk : 0<k) (a : Same x u) (b : Same y v)
    (h : Sep k x y) : Sep (2*(2*k)) u v := by
  have s := mulPos (positive 1) hk
  have t := mulPos (positive 1) s
  have i := (RelationalTail.split h u).resolve_left (fun p =>
    noLt (show u.v*x.d≤x.v*u.d from a ▸ refl _) (RelationalTail.pos s p))
  exact (RelationalTail.split i v).resolve_right (fun p =>
    noLt (show y.v*v.d≤v.v*y.d from b ▸ refl _) (RelationalTail.pos t p))


theorem cauchy (sf : Supply F) (sg : Supply G) (cx : Cauchy X) (cy : Cauchy Y)
    (cf : Cauchy F) (cg : Cauchy G) (h : Up X Y) : Cauchy (formed X F Y G) := by
  obtain ⟨m,q,n,t⟩ := h
  have ci : Cauchy (difference G F) := PrimitiveIncrement.below cg cf
  obtain ⟨K,p,j,limit⟩ := bounded (PrimitiveIncrement.supply sg sf) ci
  intro k hk
  have h1 := mulPos (positive 1) (mulPos q hk)
  have h2 := mulPos (positive 1) h1
  have h3 := mulPos (positive 1) h2
  obtain ⟨u,f⟩ := tight (show Agree X X from ⟨cx,cx⟩) (mulPos h2 (mulPos p q))
  obtain ⟨v,l⟩ := tight (show Agree Y Y from ⟨cy,cy⟩) (mulPos h2 (mulPos p q))
  obtain ⟨w,r⟩ := ci _ h3
  let N := (n+j)+(u+v)+w
  have a1 : n+j≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have a2 : u+v≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have a3 : w≤N := Nat.le_add_left _ _
  have cl := Nat.le_trans (Nat.le_add_right _ _) a2
  have cr := Nat.le_trans (Nat.le_add_left _ _) a2
  have i := Nat.le_trans (Nat.le_add_right _ _) a1
  have j' := Nat.le_trans (Nat.le_add_left _ _) a1
  refine ⟨N,?_⟩
  intro x y hx hy bad
  obtain ⟨a,h,b,g,aa,ah,bb,bg,_,xs⟩ := PrimitiveRate.late.mp hx
  obtain ⟨c,o,d,e,cc,co,dd,de,_,yz⟩ := PrimitiveRate.late.mp hy
  have sp := t _ _ (lower_cutoff i aa) (lower_cutoff i bb)
  have hs : Late (difference G F) N (add g (neg h)) := PrimitiveIncrement.late.mpr ⟨_,_,bg,ah,rfl⟩
  have hz : Late (difference G F) N (add e (neg o)) := PrimitiveIncrement.late.mpr ⟨_,_,de,co,rfl⟩
  obtain ⟨b1,b2⟩ := limit _ (lower_cutoff j' hz)
  have y1 : le (area c d y) (add e (neg o)) := by unfold le;rw [show _ = _ from yz]; exact refl _
  have y2 : le (add e (neg o)) (area c d y) := by unfold le;rw [show _ = _ from yz]; exact refl _
  have hy' := ratio q p (t _ _ (lower_cutoff i cc) (lower_cutoff i dd)) ⟨trans b1 y2,trans y1 b2⟩
  rcases RelationalTail.split (WidthCancel.propagate sp bad) (area c d y) with move | discrepancy
  · rcases RelationalTail.split move (area c b y) with left | right
    · have e := f a c (lower_cutoff cl aa) (lower_cutoff cl cc)
      exact (RateMotion.left h2 hy' left).elim e.2 e.1
    · have e := l b d (lower_cutoff cr bb) (lower_cutoff cr dd)
      exact (RateMotion.right h2 hy' right).elim e.1 e.2
  exact r _ _ (lower_cutoff a3 hs) (lower_cutoff a3 hz) (liftSep h1 yz xs discrepancy)

theorem cut (sx : Supply X) (sy : Supply Y) (sf : Supply F) (sg : Supply G)
    (cx : Cauchy X) (cy : Cauchy Y) (cf : Cauchy F) (cg : Cauchy G)
    (h : Up X Y) : CutShape.IsCut (formed X F Y G) :=
  CleanCut.cut (PrimitiveRate.supply sx sf sy sg h) (cauchy sf sg cx cy cf cg h)

#print axioms cauchy
#print axioms cut
end PrimitiveCut
