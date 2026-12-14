import TurnGroup
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive)
open ChartChord (Site SameSite)
open CircleChart (Vertex)
open RealTurn (Circle Sample)
open TurnPair (Raw det)
variable {P Q R S : Site} {p q r s : Raw} {i j k d : Bool} {n m a b : Int}

theorem reverse (p q : Raw) : det q p = -det p q := by
  rw [det,det,diff,timesComm q.1,timesComm q.2]

private theorem vec (x y z a b c : Int) :
    x*(y*c-b*z) + z*(x*b-a*y)= y*(x*c-a*z) := by
  rw [timesSub,timesSub,timesSub,Int.sub_eq_add_neg,Int.sub_eq_add_neg,shuffle,
      switch z x,timesComm z b,asc,←asc (x*_) (-(x*_)),inverse,comm 0,Int.add_zero]
  apply anti <;> simp only [timesComm,switch,slide,Int.sub_eq_add_neg] <;> exact refl _

theorem plucker (s p q r : Raw) :
    det s p * det q r + det s r * det p q = det s q * det p r := by
  have a : p.1*det q r+r.1*det p q=q.1*det p r :=
    vec p.1 q.1 r.1 p.2 q.2 r.2
  have b : p.2*det q r+r.2*det p q=q.2*det p r := by
    have g := vec p.2 q.2 r.2 p.1 q.1 r.1
    rw [det,det,det,←diff (q.1*r.2),←diff (p.1*q.2),←diff (p.1*r.2),
        timesNeg,timesNeg,timesNeg,←flipSum]
    exact congrArg Neg.neg g
  change (s.1*p.2-s.2*p.1)*_ + (s.1*r.2-s.2*r.1)*_ = (s.1*q.2-s.2*q.1)*_
  rw [subTimes,subTimes,subTimes,subJoin,slide,slide,slide,slide,slide,slide,
    ←distribute,←distribute,a,b]

def Sign (i : Bool) (a : Int) := if i then 0<a else 0< -a

private theorem pos_sum (h : 0<a) (g : 0<b) : 0<a+b := by
  have f := orderJoin (refl a) (weak g)
  rw [Int.add_zero] at f
  exact tri h f

private theorem join (h : Sign i a) (g : Sign i b) : Sign i (a+b) := by
  cases i
  · change 0< -(a+b)
    rw [flipSum]
    exact pos_sum h g
  exact pos_sum h g

private theorem scaleSign (h : Sign i a) (g : 0<b) : Sign i (a*b) := by
  cases i
  · change 0< -(a*b)
    rw [timesComm,←timesNeg]
    exact mulPos g h
  exact mulPos h g

private theorem uniq (h : Sign i a) (g : Sign j a) : i=j := by
  have f (t : 0< -a) (u : 0<a) : False :=
    noLt (refl _) (show (0:Int)<0 by have z := pos_sum u t;rw [inverse] at z;exact z)
  cases i <;> cases j
  · rfl
  · exact False.elim (f h g)
  · exact False.elim (f g h)
  rfl

theorem inside (h : 0<det p q) (g : 0<det q r)
    (x : Sign i (det s p)) (z : Sign i (det s r)) :
    Sign i (det s q * det p r) := by
  rw [←plucker]
  exact join (scaleSign x g) (scaleSign z h)

def carry (i j : Bool) : Int := if i then 0 else if j then 1 else 0
def crossing (d i j : Bool) : Int := if d then carry i j else -(carry j i)
def extra (d : Bool) : Int := if d then 0 else 1

private theorem combine (y : Sign j a) (t : Sign d b) :
    Sign (if d then j else !j) (a*b) := by
  cases d
  · have v := scaleSign y (show 0< -b from t)
    rw [timesNeg] at v
    cases j
    · change 0< - -(a*b) at v
      rw [Int.neg_neg] at v
      exact v
    exact v
  exact scaleSign y t

theorem local_balance (h : 0<det p q) (g : 0<det q r)
    (x : Sign i (det s p)) (y : Sign j (det s q)) (z : Sign k (det s r))
    (t : Sign d (det p r)) :
    carry i j + carry j k = crossing d i k + extra d := by
  have f : i=k → i=(if d then j else !j) := fun e =>
    uniq (inside h g x (e.symm ▸ z)) (combine y t)
  cases d <;> cases i <;> cases j <;> cases k <;> first | rfl | exact False.elim (Bool.noConfusion (f rfl))

def Side (S P : Site) (i : Bool) := if i then Positive S P else Positive P S

private theorem bound (e : Positive P Q) :
    ∃ m : Int, 0<m ∧ ∀ n, m≤n → ∀ A B, Sample n P A → Sample n Q B →
    0<det A.num B.num := by
  obtain ⟨k,h,r⟩ := ChartOrder.replay e
  have z := ChartOrder.prec h
  refine ⟨_,z,?_⟩
  intro n l A B a b
  have v := r _ _ _ _ (CircleSigned.trim z l a.2.1) (CircleSigned.trim z l a.2.2)
    (CircleSigned.trim z l b.2.1) (CircleSigned.trim z l b.2.2)
  have g := RelationalTail.pos (mulPos (positive 1) (mulPos (positive 1) h)) v
  change A.num.2*B.num.1*(A.den*B.den)<A.num.1*B.num.2*(A.den*B.den) at g
  rw [timesComm _ (A.den*B.den),timesComm _ (A.den*B.den)] at g
  exact (gap _ _).mp (ltUnscale (mulPos A.pos B.pos) g)

private theorem cofinal (e : Side S P i) :
    ∃ m : Int, 0<m ∧ ∀ n, m≤n → ∀ A B, Sample n S A → Sample n P B →
    Sign i (det A.num B.num) := by
  cases i
  · obtain ⟨m,h,w⟩ := bound (show Positive P S from e)
    refine ⟨m,h,?_⟩
    intro n l A B a b
    have g := w n l B A b a
    rw [reverse] at g
    exact g
  exact bound e

private theorem large (h : 0<n) (g : 0<m) : ∃ k : Int, 0<k ∧ n≤k ∧ m≤k := by
  by_cases e : n<m
  · exact ⟨m,g,weak e,refl _⟩
  exact ⟨n,h,refl _,order e⟩

theorem balance (s : Circle S) (p : Circle P) (q : Circle Q) (r : Circle R)
    (h : Positive P Q) (g : Positive Q R)
    (x : Side S P i) (y : Side S Q j) (z : Side S R k) (t : Side P R d) :
    carry i j + carry j k = crossing d i k + extra d := by
  obtain ⟨_,ha,a⟩ := bound h
  obtain ⟨_,hb,b⟩ := bound g
  obtain ⟨_,hc,c⟩ := cofinal x
  obtain ⟨_,he,e⟩ := cofinal y
  obtain ⟨_,hf,f⟩ := cofinal z
  obtain ⟨_,hw,w⟩ := cofinal t
  obtain ⟨_,hu,ua,ub⟩ := large ha hb
  obtain ⟨_,hv,vc,ve⟩ := large hc he
  obtain ⟨_,hl,lf,lw⟩ := large hf hw
  obtain ⟨_,hm,mu,mv⟩ := large hu hv
  obtain ⟨n,hn,nm,nl⟩ := large hm hl
  obtain ⟨_,ss⟩ := RealTurn.dense s n hn
  obtain ⟨_,pp⟩ := RealTurn.dense p n hn
  obtain ⟨_,qq⟩ := RealTurn.dense q n hn
  obtain ⟨_,rr⟩ := RealTurn.dense r n hn
  exact local_balance (a n (tri ua (tri mu nm)) _ _ pp qq)
    (b n (tri ub (tri mu nm)) _ _ qq rr) (c n (tri vc (tri mv nm)) _ _ ss pp)
    (e n (tri ve (tri mv nm)) _ _ ss qq) (f n (tri lf nl) _ _ ss rr)
    (w n (tri lw nl) _ _ pp rr)


theorem exclusive (s : Circle S) (p : Circle P) (x : Side S P i) (y : Side S P j) : i=j := by
  obtain ⟨_,hu,u⟩ := cofinal x
  obtain ⟨_,hv,v⟩ := cofinal y
  obtain ⟨n,h,a,b⟩ := large hu hv
  obtain ⟨_,ss⟩ := RealTurn.dense s n h
  obtain ⟨_,pp⟩ := RealTurn.dense p n h
  exact uniq (u _ a _ _ ss pp) (v _ b _ _ ss pp)

theorem criterion (s : Circle S) (p : Circle P) (q : Circle Q) (r : Circle R)
    (h : Positive P Q) (g : Positive Q R)
    (x : Side S P i) (y : Side S Q j) (z : Side S R k) (t : Side P R d) :
    carry i j + carry j k = crossing d i k ↔ Positive P R := by
  rw [balance s p q r h g x y z t]
  constructor
  · intro f
    cases d
    · exact False.elim (noLt (refl (crossing false i k)) (show crossing false i k < crossing false i k from (show crossing false i k +1 ≤ crossing false i k by rw [←show extra false=1 from rfl,f];exact refl _)))
    exact t
  intro e
  have l := exclusive p r t (i:=d) (j:=true) e
  rw [l]
  exact Int.add_zero _

#print axioms exclusive
#print axioms criterion
#print axioms reverse
#print axioms plucker
#print axioms inside
#print axioms local_balance
#print axioms balance
end TurnFlux
