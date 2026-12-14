import UniformCellPlan
set_option autoImplicit false
namespace ModulusZone

-- No exact target value and no shared row between names are assumed.
-- Cauchy control is needed only at the center. The modulus may become
-- valid arbitrarily late at each individual point in this zone.
structure Window {X : Type} (f : Nat → X → Value) (S : Int) where
  pos : 0<S
  center : X
  inside : X → Prop
  stage : Nat
  stable : ∀ n, stage≤n → fineStep S (f stage center) (f n center)
  localMod : ∀ x, inside x → ∃ j, ∀ n, j≤n → fineStep S (f n center) (f n x)

variable {X : Type} {f : Nat → X → Value} {S T : Int}
def Window.band (A : Window f S) := output S A.pos (f A.stage A.center)
def Window.p (A : Window f S) := tick S (f A.stage A.center)

theorem tail_in (A : Window f S) {x : X} (u : A.inside x) :
    ∃ N, ∀ n, N≤n → InBand A.band (f n x) := by
  obtain ⟨j,g⟩ := A.localMod x u
  exact ⟨max A.stage j,fun n h => two_steps A.pos
    (A.stable n (Nat.le_trans (Nat.le_max_left _ _) h))
    (g n (Nat.le_trans (Nat.le_max_right _ _) h))⟩

theorem cauchy_cross (A : Window f S) (B : Window f T) {x : X}
    (u : A.inside x) (v : B.inside x) : Cross A.band B.band := by
  obtain ⟨i,g⟩ := tail_in A u
  obtain ⟨j,h⟩ := tail_in B v
  exact overlap (g (max i j) (Nat.le_max_left _ _)) (h (max i j) (Nat.le_max_right _ _))

-- A common finite overlay is given by its atoms. w is their cleared mass.
-- A i and B i point to the two original cells, NOT new rounded samples.
def sum (u : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum u n + u n

theorem overlay (n : Nat) (w : Nat → Int) (A : Nat → Window f S) (B : Nat → Window f T)
    (cover : ∀ i, i<n → 0≤w i ∧ (0<w i →
      ∃ x, (A i).inside x ∧ (B i).inside x)) :
    let a := sum (fun i => w i*(A i).p) n
    let b := sum (fun i => w i*(B i).p) n
    let m := sum w n;
    T*(a-m) ≤ S*(b+m) ∧ S*(b-m) ≤ T*(a+m) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have prev := ih (fun i hi => cover i (by omega))
    obtain ⟨pos,row⟩ := cover n (by omega)
    have t : T*(w n*(A n).p-w n) ≤ S*(w n*(B n).p+w n) ∧
        S*(w n*(B n).p-w n) ≤ T*(w n*(A n).p+w n) := by
      by_cases h : 0<w n
      · obtain ⟨x,u,v⟩ := row h
        obtain ⟨l,r⟩ := cauchy_cross _ _ u v
        have l' := Int.mul_le_mul_of_nonneg_left l pos
        have r' := Int.mul_le_mul_of_nonneg_left r pos
        simp only [Window.band,Window.p,output,Int.mul_add,Int.add_mul,Int.sub_mul,
          Int.mul_sub,Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l' r' ⊢
        exact ⟨l',r'⟩
      · simp [show w n=0 by omega]
    simp only [sum,Int.mul_add,Int.mul_sub] at prev t ⊢
    constructor <;> omega

#print axioms tail_in
#print axioms cauchy_cross
#print axioms overlay
end ModulusZone
