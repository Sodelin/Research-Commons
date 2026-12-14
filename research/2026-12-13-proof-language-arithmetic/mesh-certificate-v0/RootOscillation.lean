import GaugeOrdinary
import WindowOscillation
set_option autoImplicit false
namespace RootOscillation
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (Sat Same)
open GaugeOrdinary (clip)
open ArbitraryTag (Lip)
open WindowOscillation (Uniform)

def sq (u : Value) : Value := ⟨u.v*u.v,u.d*u.d,mulPos u.pos u.pos⟩
def G (x u : Value) := 0≤u.v ∧ Same x (sq u)
def zero : Value := ⟨0,1,positive 0⟩
def one : Value := ⟨1,1,positive 0⟩
variable {x y u v : Value} {j : Int}

private theorem sqSame (h : Same x y) : Same (sq x) (sq y) := by
  unfold Same at h
  have t := congrArg (fun a : Int => a*a) h
  dsimp only [Same,sq] at t ⊢
  simp only [timesComm,slide,switch] at t ⊢
  exact t

theorem stable (h : Sat G x u) : G x u := by
  obtain ⟨r,s,⟨p,e⟩,l,m⟩ := h
  refine ⟨?_,AdjacentSplice.same_trans (show Same x r from l.symm)
    (AdjacentSplice.same_trans e (sqSame m))⟩
  have t := rightScale u.pos p
  rw [zeroTimes,show s.v*u.d=u.v*s.d from m,timesComm u.v] at t
  exact unscale s.pos (by rw [Int.mul_zero];exact t)

private theorem transport (e : Same x u) (f : Same y v) (h : Sep j x y) : Sep j u v := by
  have p := scale (mulPos u.pos v.pos) h
  apply unscale (mulPos x.pos y.pos)
  have a := congrArg (fun t => (x.d*u.d)*t) (show y.v*v.d=v.v*y.d from f)
  have b := congrArg (fun t => (y.d*v.d)*t) (show x.v*u.d=u.v*x.d from e)
  dsimp only at a b
  rw [switch (u.d*v.d) j,timesSub] at p
  rw [switch (x.d*y.d) j,timesSub]
  simp only [timesComm,slide,switch] at p a b ⊢
  rw [a,b] at p
  exact p

private theorem sqDiff (a b : Int) : (a-b)*(a+b)=a*a-b*b := by
  rw [subTimes,distribute,distribute,timesComm b a,comm (a*a),
    ←subJoin,diag,comm 0,Int.add_zero]

theorem holder (hj : 0<j) (p : Sat G x u) (q : Sat G y v) (s : Sep j v u) :
    Sep (j*j) y x := by
  obtain ⟨_,e⟩ := stable p
  obtain ⟨h,f⟩ := stable q
  apply transport (show Same (sq v) y from f.symm) (show Same (sq u) x from e.symm)
  have t := rightScale u.pos h
  rw [zeroTimes] at t
  have g := negOrder t
  rw [Int.neg_zero] at g
  have z := scale hj (orderJoin (refl (u.v*v.d)) (tri g t))
  have w := tri s z
  have d := mulPos v.pos u.pos
  have k := rightScale d s
  have r := scale (show 0<j*(u.v*v.d-v.v*u.d) from tri d s) w
  have b := tri k r
  rw [slide j, switch (u.v*v.d-v.v*u.d),sqDiff] at b
  dsimp only [RelationalTail.Sep,sq]
  simp only [timesSub,timesComm,slide,switch] at b ⊢
  exact b

theorem uniform (a b : Value) : Uniform G a b := by
  intro j hj
  obtain ⟨m,e⟩ := oneRep (mulPos hj hj)
  refine ⟨m,?_⟩
  intro x y u v _ _ p q _ r
  apply order
  intro bad
  apply r
  change Sep (Int.ofNat (m+1)) y x
  rw [←e]
  apply holder hj p q
  unfold RelationalTail.Sep
  rw [timesComm v.d]
  exact weak bad

#print axioms stable
#print axioms holder
#print axioms uniform

private theorem once (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]

theorem not_lip (L : Int) : ¬Lip (clip G zero one) L := by
  intro h
  have found : ∃ d : Int, 0<d ∧ L<d := by
    by_cases p : 0<L
    · exact ⟨L+1,tri p (weak (show L<L+1 from refl _)),refl _⟩
    · exact ⟨1,positive 0,weakStrict (order p) (positive 0)⟩
  obtain ⟨d,p,r⟩ := found
  let t : Value := ⟨1,d,p⟩
  have z : clip G zero one zero zero := by
    exact ⟨⟨refl _,rfl⟩,refl _,weak (positive 0)⟩
  have v : clip G zero one (sq t) t := by
    refine ⟨⟨weak (positive 0),rfl⟩,?_,?_⟩
    · change 0*(d*d)≤1
      rw [zeroTimes];exact weak (positive 0)
    · change 1≤1*(d*d)
      rw [Int.one_mul];exact mulPos p p
  have t' : (sq t).v*zero.d-zero.v*(sq t).d=1 := by
    change 1-0*(d*d)=1
    rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  have a := h _ _ _ _ v z 1 (by rw [t'];decide) (by rw [t'];exact refl _)
  change (d*d)*1*(1-0*d) ≤ d*1*(L*1) at a
  rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,once,once,once,once] at a
  exact noLt (unscale p a) r

private theorem castLe {i k : Nat} (h : i≤k) : Int.ofNat i≤Int.ofNat k := by
  have p : Int.ofNat i+Int.ofNat (k-i)=Int.ofNat k := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat k-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem width (i : Nat) :
    Int.ofNat (i+1)*Int.ofNat (i+1)-Int.ofNat i*Int.ofNat i =
      Int.ofNat i+Int.ofNat (i+1) := by
  let u := Int.ofNat i
  change (u+1)*(u+1)-u*u=u+(u+1)
  rw [distributeLeft,Int.one_mul,distribute,once,asc,comm (u*u),
      Int.sub_eq_add_neg,asc,inverse,Int.add_zero]

theorem every (n : Nat) : ∃ z, window G zero one n z := by
  let N := (n+1)+(n+1)+1
  let m := Int.ofNat N
  have mp : 0<m := positive _
  let node := fun i => Int.ofNat i*Int.ofNat i
  have ord (i : Nat) (_ : i<N) : node i≤node (i+1) := by
    have z := orderJoin (castLe (Nat.zero_le i)) (castLe (Nat.zero_le (i+1)))
    rw [←width] at z
    have w := orderJoin z (refl (node i))
    change 0+node i≤node (i+1)-node i+node i at w
    rw [comm 0,Int.add_zero,Int.sub_eq_add_neg,asc,comm (-node i),inverse,Int.add_zero] at w
    exact w
  let p : CoordinateStocks.Native := ⟨m*m,mulPos mp mp,N,node,ord⟩
  let A : ArbitraryTag.Table (Sat G) p :=
    { S:=m, pos:=mp, h:=m+m, tag:=node, val:=Int.ofNat
      inside:=fun i hi => ⟨refl _,ord i hi⟩
      mesh:=by
        intro i hi
        change node (i+1)-node i≤m+m
        rw [show node (i+1)-node i=_ from width i]
        exact orderJoin (castLe (Nat.le_of_lt hi)) (castLe hi)
      valid:=by
        intro i _
        exact AdjacentSplice.includes ⟨castLe (Nat.zero_le i),rfl⟩ }
  refine ⟨_,p,?_,?_,A,?_,rfl⟩
  · change 0*1=0*(m*m)
    rw [zeroTimes,zeroTimes]
  · change m*m*1=1*(m*m)
    exact timesComm _ _
  · change Int.ofNat (n+1)*(m+m)<m*m
    rw [distribute,←distributeLeft,timesComm _ m]
    exact ltScale mp (refl _)

theorem cut : CutShape.IsCut (window G zero one) :=
  CleanCut.cut (WindowAddition.supplied every)
    (WindowOscillation.cauchy (weak (positive 0)) (uniform zero one))

#print axioms not_lip
#print axioms every
#print axioms cut
end RootOscillation
