import WindowOverlay
import OverlayGeometry
set_option autoImplicit false
namespace WindowGeometry
open OverlayGeometry ModulusZone

theorem add (f g : Nat → Int) (n : Nat) :
    roll (fun i => f i+g i) n = roll f n+roll g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [roll,ih]; omega

theorem mul (f : Nat → Int) (n : Nat) (v : Int) :
    roll (fun i => f i*v) n = roll f n*v := by
  induction n with
  | zero => simp [roll]
  | succ n ih => simp only [roll,ih,Int.add_mul]

theorem le (f g : Nat → Int) (n : Nat) (h : ∀ i, i<n → f i≤g i) :
    roll f n≤roll g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [roll,roll]
    exact Int.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem eq (f g : Nat → Int) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    roll f n=roll g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roll,roll,ih (fun i hi => h i (by omega)),h n (by omega)]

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
  · exact Int.mul_le_mul_of_nonneg_left (h i hi j hj hp) nn
  · simp [F,G,show mass p q i j=0 by omega]

theorem tilt (p : Grid a b) (f : Nat → Int) (h k : Int) :
    score p (fun i => k*(f i+h)) = k*(score p f+(b-a)*h) := by
  have aux (n : Nat) :
      roll (fun i => (p.node (i+1)-p.node i)*(k*(f i+h))) n =
        k*(roll (fun i => (p.node (i+1)-p.node i)*f i) n+(p.node n-p.node 0)*h) := by
    induction n with
    | zero => simp [roll]
    | succ n ih =>
      rw [roll,ih,roll]
      simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      omega
  simpa only [score,p.first,p.final] using aux p.last

variable {X : Type} {F : Nat → X → Value} {S T : Int}
def Covers (point : Int → X) (p : Grid a b) (A : Nat → Window F S) :=
  ∀ i, i<p.last → ∀ t, p.node i≤t → t<p.node (i+1) → (A i).inside (point t)

theorem left_witness {l r s t : Int} (h : 0<OverlayGeometry.overlap l r s t) :
    l≤max l s ∧ max l s<r ∧ s≤max l s ∧ max l s<t := by
  unfold OverlayGeometry.overlap at h
  dsimp only at h
  refine ⟨?_,?_,?_,?_⟩ <;> repeat' (first | split at h | omega)

theorem directed (p q : Grid a b) (point : Int → X)
    (A : Nat → Window F S) (B : Nat → Window F T)
    (ca : Covers point p A) (cb : Covers point q B) :
    T*(score p (fun i => (A i).p)-(b-a)) ≤ S*(score q (fun j => (B j).p)+(b-a)) := by
  have h : score p (fun i => T*((A i).p+(-1))) ≤ score q (fun j => S*((B j).p+1)) := by
    apply transport
    intro i hi j hj pos
    obtain ⟨x,y,u,v⟩ := left_witness pos
    have z := (cauchy_cross _ _ (ca i hi _ x y) (cb j hj _ u v)).1
    simpa only [Window.band,Window.p,output,Int.sub_eq_add_neg,Int.mul_comm] using z
  rw [tilt,tilt,Int.mul_neg,Int.mul_one,←Int.sub_eq_add_neg] at h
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
