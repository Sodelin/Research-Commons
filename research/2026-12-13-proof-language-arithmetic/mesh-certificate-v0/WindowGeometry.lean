import SignedOrderCore
import WindowOverlay
import OverlayGeometry
set_option autoImplicit false
namespace WindowGeometry
open OverlayGeometry ModulusZone

open PairArithmetic SignedOrderCore

theorem add (f g : Nat → Int) (n : Nat) :
    roll (fun i => f i+g i) n = roll f n+roll g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [roll,roll,roll,ih,shuffle]

theorem mul (f : Nat → Int) (n : Nat) (v : Int) :
    roll (fun i => f i*v) n = roll f n*v := by
  induction n with
  | zero => exact (zeroTimes _).symm
  | succ n ih => rw [roll,roll,ih,distributeLeft]

theorem le (f g : Nat → Int) (n : Nat) (h : ∀ i, i<n → f i≤g i) :
    roll f n≤roll g n := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    rw [roll,roll]
    exact orderJoin (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _)))) (h n (Nat.lt_succ_self _))

theorem eq (f g : Nat → Int) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    roll f n=roll g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roll,roll,ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _))),h n (Nat.lt_succ_self _)]

theorem fubini (f : Nat → Nat → Int) (n m : Nat) :
    roll (fun i => roll (f i) m) n = roll (fun j => roll (fun i => f i j) n) m := by
  induction n with
  | zero =>
    change 0=roll (fun _ => 0) m
    induction m with
    | zero => rfl
    | succ m ih => rw [roll,←ih,Int.add_zero]
  | succ n ih =>
    rw [roll,ih,←add]
    rfl

variable {a b : Int}
def score (p : Grid a b) (f : Nat → Int) :=
  roll (fun i => (p.node (i+1)-p.node i)*f i) p.last

theorem transport (p q : Grid a b) (f g : Nat → Int)
    (h : ∀ i, i<p.last → ∀ j, j<q.last → 0<mass p q i j → f i≤g j) :
    score p f ≤ score q g := by
  let F := fun i j => mass p q i j*f i
  let G := fun i j => mass p q i j*g j
  have L : score p f=roll (fun i => roll (F i) q.last) p.last := by
    apply eq
    intro i hi
    dsimp only [F]; rw [mul,row p q i hi]
  have R : score q g=roll (fun j => roll (fun i => G i j) p.last) q.last := by
    apply eq
    intro j hj
    dsimp only [G]; rw [mul,column p q j hj]
  rw [L,R,←fubini G]
  apply le
  intro i hi
  apply le
  intro j hj
  have nn : 0≤mass p q i j := nonnegative _ _ _ _
  by_cases hp : 0<mass p q i j
  · exact scale hp (h i hi j hj hp)
  · dsimp only [F,G]
    rw [anti (order hp) nn,zeroTimes,zeroTimes]
    exact refl _

theorem tilt (p : Grid a b) (f : Nat → Int) (h k : Int) :
    score p (fun i => k*(f i+h)) = k*(score p f+(b-a)*h) := by
  have aux (n : Nat) :
      roll (fun i => (p.node (i+1)-p.node i)*(k*(f i+h))) n =
        k*(roll (fun i => (p.node (i+1)-p.node i)*f i) n+(p.node n-p.node 0)*h) := by
    induction n with
    | zero =>
      change 0=k*(0+(p.node 0-p.node 0)*h)
      rw [diag,zeroTimes,Int.add_zero, Int.mul_zero]
    | succ n ih =>
      rw [roll,ih,roll,switch _ k,distribute (p.node (n+1)-p.node n),←distribute,
          shuffle _ _ ((p.node (n+1)-p.node n)*f n),←distributeLeft,close]
  have z := aux p.last
  rw [p.first,p.final] at z
  exact z

variable {X : Type} {F : Nat → X → Value} {S T : Int}
def Covers (point : Int → X) (p : Grid a b) (A : Nat → Window F S) :=
  ∀ i, i<p.last → ∀ t, p.node i≤t → t<p.node (i+1) → (A i).inside (point t)

theorem left_witness {l r s t : Int} (h : 0<OverlayGeometry.overlap l r s t) :
    l≤max l s ∧ max l s<r ∧ s≤max l s ∧ max l s<t := by
  let l' := if s<l then l else s
  let u' := if r<t then r else t
  have low : l≤l' ∧ s≤l' := by
    unfold l'
    split
    next t => exact ⟨refl _,weak t⟩
    next t => exact ⟨order t,refl _⟩
  have high : u'≤r ∧ u'≤t := by
    unfold u'
    split
    next t => exact ⟨refl _,weak t⟩
    next t => exact ⟨order t,refl _⟩
  have width : l'<u' := by
    change 0<(if u'<l' then (0:Int) else u'-l') at h
    split at h
    · exact False.elim (noLt (refl _) h)
    · exact (gap _ _).mpr h
  have e : max l s = l' := by
    rw [Int.max_def]
    unfold l'
    by_cases p : s<l
    · rw [if_pos p,if_neg (fun q => noLt q p)]
    · rw [if_neg p,if_pos (order p)]
  rw [e]
  exact ⟨low.1,tri (show l'+1≤u' from width) high.1,low.2,tri (show l'+1≤u' from width) high.2⟩

theorem directed (p q : Grid a b) (point : Int → X)
    (A : Nat → Window F S) (B : Nat → Window F T)
    (ca : Covers point p A) (cb : Covers point q B) :
    T*(score p (fun i => (A i).p)-(b-a)) ≤ S*(score q (fun j => (B j).p)+(b-a)) := by
  have h : score p (fun i => T*((A i).p+(-1))) ≤ score q (fun j => S*((B j).p+1)) := by
    apply transport
    intro i hi j hj pos
    obtain ⟨x,y,u,v⟩ := left_witness pos
    have z := (cauchy_cross _ _ (ca i hi _ x y) (cb j hj _ u v)).1
    simpa only [Window.band,Window.p,output,Int.sub_eq_add_neg,timesComm] using z
  rw [tilt,tilt,timesNeg, timesComm _ 1, Int.one_mul,←Int.sub_eq_add_neg] at h
  exact h

theorem independent (p q : Grid a b) (point : Int → X)
    (A : Nat → Window F S) (B : Nat → Window F T)
    (ca : Covers point p A) (cb : Covers point q B) :
    let u := score p (fun i => (A i).p)
    let v := score q (fun j => (B j).p)
    T*(u-(b-a)) ≤ S*(v+(b-a)) ∧ S*(v-(b-a)) ≤ T*(u+(b-a)) :=
  ⟨directed p q point A B ca cb, directed q p point B A cb ca⟩

#print axioms left_witness
#print axioms tilt
#print axioms transport
#print axioms fubini
#print axioms independent
end WindowGeometry
