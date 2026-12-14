import CircleResidual
import RateMotion
set_option autoImplicit false
namespace CircleCartesian
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late Cauchy Supply Family)
open CutHost (Point rat)
open WindowSlope (le area)
open MovingWindow (atom)
open CircleChart (X Y sq point nonneg scale0 trans inversePoint stock_pos)
open CircleCompletion (Valid Domain Snap)
open SimplePole (mag)
variable {A B T U : Point} {x y t r s u v : Value} {a b d k n : Int}


open CircleCompletion (trim nearer)
open RelationalTail (Lower Upper)

private theorem amplitude (v : Valid x) : le (atom (-1)) x ∧ le x (atom 1) :=
  ⟨trans (show le (atom (-1)) (atom 0) from (show (-1:Int)≤0 by decide)) v.1,v.2⟩

private theorem wide (v : Valid x) : Sep 1 (atom (-1)) x := by
  change 1*x.d≤1*(x.v*1-(-1)*x.d)
  rw [Int.one_mul,Int.one_mul,timesComm x.v,Int.one_mul,timesComm (-1),timesNeg,
    timesComm x.d 1,Int.one_mul, Int.sub_eq_add_neg, Int.neg_neg]
  have g := orderJoin (valid_iff.mp v).1 (refl x.d)
  rw [comm 0,Int.add_zero] at g
  exact g

private theorem exact_chart (t : Value) :
    AdjacentSplice.Same (area (atom (-1)) (point t).1 t) (point t).2 := by
  change (X t*1-(-1)*mag t)*t.v * mag t = Y t*(mag t*1*t.d)
  have m : mag t+X t=t.d*t.d+t.d*t.d := by
    unfold mag X
    rw [Int.sub_eq_add_neg,comm (t.v*t.v),shuffle,inverse,Int.add_zero]
  rw [timesComm (X t),Int.one_mul,timesComm (-1),timesNeg,timesComm (mag t),Int.one_mul,
    Int.sub_eq_add_neg,Int.neg_neg,comm (X t),m,Y,show (2:Int)=1+1 from rfl,distributeLeft 1 1,
    Int.one_mul,distributeLeft,distributeLeft,distributeLeft]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

private theorem pull (hk : 0<k) (h : Snap (2*k) B (point t).2)
    (e : Snap (2*k) B (point u).2) :
    ¬Sep k (area (atom (-1)) (point t).1 t) (area (atom (-1)) (point u).1 u) := by
  intro g
  have a := exact_chart t
  have b := exact_chart u
  have l {x y : Value} (e : AdjacentSplice.Same x y) : le x y := by
    unfold le
    rw [e]; exact refl _
  exact nearer hk h e (CutMesh.right hk (l b)
    (CutMesh.left hk (l (show AdjacentSplice.Same (point t).2 _ from a.symm)) g))

def demand (k : Int) := 2*(2*k)
theorem demand_pos (hk : 0<k) : 0<demand k := mulPos (positive 1) (mulPos (positive 1) hk)

theorem inverse_bound (hk : 0<k) (f : Match (demand k) A B t)
    (g : Match (demand k) A B u) : ¬Sep k t u := by
  intro bad
  have s := WidthCancel.propagate (wide (projection_valid f.1).1) bad
  rw [Int.one_mul] at s
  have d : 0<2*k := mulPos (positive 1) hk
  rcases RelationalTail.split s (area (atom (-1)) (point u).1 u) with e|e
  · exact pull d f.2.2 g.2.2 e
  have h := RateMotion.right d (amplitude g.1) e
  rw [timesComm (2*k),Int.one_mul] at h
  exact h.elim (nearer d g.2.1 f.2.1) (nearer d f.2.1 g.2.1)


def read (A B : Point) : Family := fun n t => Match (Int.ofNat (n+1)) A B t

theorem supply (e : Unit A B) : Supply (read A B) := by
  intro n
  obtain ⟨t,h⟩ := dense.mp e _ (positive n)
  exact ⟨t,n,Nat.le_refl n,h⟩

theorem eventually (A B : Point) (hk : 0<k) :
    ∃ n, ∀ t, Late (read A B) n t → Match k A B t := by
  obtain ⟨n,rfl⟩ := oneRep hk
  refine ⟨n,?_⟩
  rintro t ⟨m,w,h⟩
  have r : Int.ofNat n+Int.ofNat (m-n)=Int.ofNat m := congrArg Int.ofNat (cut w)
  have g : Int.ofNat n ≤ Int.ofNat m := by
    change Int.NonNeg (Int.ofNat m-Int.ofNat n)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  have l : Int.ofNat (n+1) ≤ Int.ofNat (m+1) := orderJoin g (refl (1:Int))
  exact ⟨h.1,trim hk l h.2.1,trim hk l h.2.2⟩

theorem cauchy (A B : Point) : Cauchy (read A B) := by
  intro k hk
  obtain ⟨n,h⟩ := eventually A B (demand_pos hk)
  exact ⟨n,fun x y u v => inverse_bound hk (h y v) (h x u)⟩

def parameter (e : Unit A B) := CutHost.value (CleanCut.cut (supply e) (cauchy A B))

private theorem separate {x y : Value} (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have t := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at t
  exact t

theorem domain (e : Unit A B) : Domain (parameter e) := by
  constructor
  · constructor
    · intro p h
      have g := separate (show CutAudit.lt p (atom 0) from h)
      have d := mulPos p.pos (atom 0).pos
      refine ⟨_,d,0,?_⟩
      rintro t ⟨n,_,w⟩
      exact CutMesh.right d w.1.1 g
    intro p h
    obtain ⟨k,hk,n,g⟩ := h
    obtain ⟨t,w⟩ := supply e n
    have r := g _ w
    obtain ⟨i,_,v⟩ := w
    exact RelationalTail.pos hk (CutMesh.left hk v.1.1 r)
  constructor
  · intro p h
    obtain ⟨k,hk,n,g⟩ := h
    obtain ⟨t,w⟩ := supply e n
    have r := g _ w
    obtain ⟨i,_,v⟩ := w
    exact RelationalTail.pos hk (CutMesh.right hk v.1.2 r)
  intro p h
  have g := separate (show CutAudit.lt (atom 1) p from h)
  have d := mulPos (atom 1).pos p.pos
  refine ⟨_,d,0,?_⟩
  rintro t ⟨n,_,w⟩
  exact CutMesh.left d w.1.2 g

theorem tracking (e : Unit A B) (hk : 0<k) :
    ∃ n, ∀ t, Late (read A B) n t → Snap k (parameter e) t := by
  let P := parameter e
  obtain ⟨_,l⟩ := P.left
  obtain ⟨_,r⟩ := P.right
  obtain ⟨x,y,f,g,w⟩ := CutMesh.narrow P.core l r hk
  obtain ⟨i,hi,n,h⟩ := (show Lower (read A B) x from f)
  obtain ⟨j,hj,m,z⟩ := (show Upper (read A B) y from g)
  refine ⟨n+m,?_⟩
  intro t s
  have a := RelationalTail.pos hi (h t (RelationalTail.lower_cutoff (Nat.le_add_right _ _) s))
  have b := RelationalTail.pos hj (z t (RelationalTail.lower_cutoff (Nat.le_add_left _ _) s))
  obtain ⟨q,_,v⟩ := s
  exact ⟨v.1.1,v.1.2,⟨y,g,fun d => w (CutMesh.left hk (weak a) d)⟩,
    x,f,fun d => w (CutMesh.right hk (weak b) d)⟩

def Chart (A B T : Point) := Domain T ∧
  ∀ k : Int, 0<k → ∃ t, Snap k T t ∧ Match k A B t

theorem realize (e : Unit A B) : Chart A B (parameter e) := by
  refine ⟨domain e,?_⟩
  intro k hk
  obtain ⟨n,f⟩ := eventually A B hk
  obtain ⟨m,g⟩ := tracking e hk
  obtain ⟨t,r⟩ := supply e (n+m)
  exact ⟨_,g _ (RelationalTail.lower_cutoff (Nat.le_add_left _ _) r),
    f _ (RelationalTail.lower_cutoff (Nat.le_add_right _ _) r)⟩

theorem coverage : Unit A B ↔ ∃ T, Chart A B T := by
  refine ⟨fun e => ⟨_,realize e⟩,?_⟩
  rintro ⟨T,h⟩
  apply dense.mpr
  intro k hk
  obtain ⟨t,_,f⟩ := h.2 k hk
  exact ⟨_,f⟩


private theorem not_less (f : Chart A B T) (g : Chart A B U) : ¬CutHost.less T U := by
  rintro ⟨p,a,b⟩
  obtain ⟨q,l,r⟩ := U.core.left p b
  have k := mulPos p.pos q.pos
  have j := mulPos (positive 1) k
  have m := mulPos (positive 1) j
  obtain ⟨t,s,h⟩ := f.2 _ (demand_pos m)
  obtain ⟨u,v,d⟩ := g.2 _ (demand_pos m)
  have le4 : 2*(2*(p.d*q.d))≤demand (2*(2*(p.d*q.d))) := by
    have d := rightScale m (show (1:Int)≤2 by decide)
    rw [Int.one_mul] at d
    exact tri d (scale (positive 1) d)
  obtain ⟨w,b',z⟩ := (trim m le4 s).2.2.2
  obtain ⟨x,a',o⟩ := (trim m le4 v).2.2.1
  have e := CutMesh.left k (weak (CutAudit.separated T.core b' a))
    (CutMesh.right k (weak (CutAudit.separated U.core r a')) (separate l))
  rcases RelationalTail.split e t with q|q
  · exact (RelationalTail.split q t).elim z (fun bad => noLt (refl _) (RelationalTail.pos m bad))
  exact (RelationalTail.split q u).elim (inverse_bound m
    (by exact h) (by exact d)) o

theorem unique (f : Chart A B T) (g : Chart A B U) : CutHost.Same T U :=
  CutHost.tight (not_less f g) (not_less g f)

#print axioms inverse_bound
#print axioms supply
#print axioms eventually
#print axioms cauchy
#print axioms domain
#print axioms tracking
#print axioms realize
#print axioms coverage
#print axioms unique
end CircleCartesian
