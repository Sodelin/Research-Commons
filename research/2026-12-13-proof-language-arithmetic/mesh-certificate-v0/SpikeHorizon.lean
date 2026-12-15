import SpikeHaltBuild
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
open Spike.Stack.Twin.Stair.Binary

variable (g : Nat → Nat) (n h : Nat)
def Horizon := ∀ i, n ≤ i → 0 < g i → ∃ k, k ≤ h ∧ 0 < g (n+k)
def positiveAt : ∀ k, Decidable (0 < g (n+k)) := fun k => inferInstanceAs (Decidable (0 < g (n+k)))
def checkGap := scan (positiveAt g n) (h+1)

theorem positive_sound {k : Nat} (u : checkGap g n h = some k) :
    k ≤ h ∧ 0 < g (n+k) ∧ ∀ t, t < k → ¬0 < g (n+t) := by
  unfold checkGap at u
  rcases checked (positiveAt g n) (h+1) with ⟨e,_⟩ | ⟨i,e,l,p⟩
  · rw [e] at u; cases u
  · rw [e] at u
    cases u
    exact ⟨Nat.le_of_lt_succ l,p⟩

theorem exact_horizon : Horizon g n h ↔ (checkGap g n h = none ↔ Halt g n) := by
  constructor
  · intro f
    constructor
    · intro m i l
      cases Nat.decEq (g i) 0 with
      | isTrue u => exact u
      | isFalse u =>
        obtain ⟨k,b,p⟩ := f i l (Nat.pos_of_ne_zero u)
        unfold checkGap at m
        rcases checked (positiveAt g n) (h+1) with ⟨_,q⟩|⟨_,e,_⟩
        · exact False.elim (q k (Nat.lt_succ_of_le b) p)
        · rw [e] at m; cases m
    · intro s
      cases t : checkGap g n h with
      | none => rfl
      | some k => exact False.elim (Nat.ne_of_gt (positive_sound g n h t).2.1
          (s _ (Nat.le_add_right n k)))
  · intro f i l p
    cases t : checkGap g n h with
    | none => exact False.elim (Nat.ne_of_gt p (f.mp t i l))
    | some k => exact ⟨k,(positive_sound g n h t).1,(positive_sound g n h t).2.1⟩

variable (a d : Nat)
theorem dark_certificate (hd : 0 < d) {k : Nat} (u : checkGap g n h = some k)
    {s : Nat → Bool} (r : realizes a d g s) :
    revised a d g n ≤ lo a d g (n+k+1) ∧ s (lo a d g (n+k+1)) = false := by
  have z := Nat.ne_of_gt (positive_sound g n h u).2.1
  constructor
  · exact Nat.le_trans (ascending a d g (Nat.le_add_right n k)) (Nat.le_add_right _ _)
  · apply (necessary a d g r _).2 (n+k+1)
    exact ⟨Nat.le_refl _, by rw [lo,revised,if_neg z]; exact Nat.lt_add_of_pos_right hd⟩

def stopOrHit (f : Horizon g n h) :
    (Subtype (fun s => realizes a d g s ∧ LitFrom s (revised a d g n))) ⊕
    (Subtype (fun k => k ≤ h ∧ 0 < g (n+k) ∧ ∀ t, t < k → ¬0 < g (n+t))) :=
  match t : checkGap g n h with
  | none => .inl (haltBuild a d g n (((exact_horizon g n h).mp f).mp t))
  | some k => .inr ⟨k,positive_sound g n h t⟩

theorem sharp_horizon :
    ∃ x y : Nat → Nat, Horizon x n h ∧ Horizon y n h ∧
      (∀ j, j < n+h → x j = y j) ∧ Halt x n ∧ ¬Halt y n := by
  let y := lateGap (n+h) 1
  have e : y (n+h) = 1 := if_pos rfl
  refine ⟨fun _ => 0,y,fun i _ p => False.elim (Nat.lt_irrefl _ p),
    fun _ _ _ => ⟨h,Nat.le_refl _,by rw [e];exact Nat.succ_pos _⟩,
    fun j b => (if_neg (Nat.ne_of_lt b)).symm, fun _ _ => rfl,?_⟩
  intro m
  have z := m _ (Nat.le_add_right n h)
  rw [e] at z
  cases z

variable (H : Nat → Nat)
def budget : Nat → Nat
  | 0 => 0
  | j+1 => budget j + H (budget j) + 1

variable (f : ∀ i, Horizon g i (H i))
include f in
theorem finite_horizon (j : Nat) :
    Halt g (budget H j) ∨ j ≤ revised a d g (budget H j) := by
  induction j with
  | zero => exact .inr (Nat.zero_le _)
  | succ j ih =>
    let b := budget H j
    have grow : b ≤ budget H (j+1) := Nat.le.step (Nat.le_add_right _ _)
    cases t : checkGap g b (H b) with
    | none =>
      have w := ((exact_horizon g b (H b)).mp (f b)).mp t
      exact .inl (fun i l => w i (Nat.le_trans grow l))
    | some k =>
      obtain ⟨u,v,_⟩ := positive_sound _ _ _ t
      cases ih with
      | inl halt => exact False.elim (Nat.ne_of_gt v (halt _ (Nat.le_add_right b k)))
      | inr paid =>
        apply Or.inr
        have lp := Nat.le_trans paid (ascending a d g (Nat.le_add_right b k))
        have q : j+1 ≤ revised a d g (b+k+1) := by
          rw [revised,if_neg (Nat.ne_of_gt v)]
          exact Nat.le_trans (Nat.lt_of_le_of_lt lp (Nat.lt_add_of_pos_right v)) (Nat.le_add_right _ _)
        exact Nat.le_trans q (ascending a d g (Nat.succ_le_succ (Nat.add_le_add_left u b)))

def boundedDec (proof : ∀ i, Horizon g i (H i)) (j : Nat) :
    Decidable (forbidden a d g (fun _ => True) j) :=
  match finiteDec a d g (budget H (j+1)) j with
  | .isTrue p => .isTrue (by obtain ⟨i,_,q⟩ := p; exact ⟨i,True.intro,q⟩)
  | .isFalse p => .isFalse (by
      rintro ⟨i,_,l,b⟩
      cases Nat.lt_or_ge (budget H (j+1)) i with
      | inr e => exact p ⟨i,e,l,b⟩
      | inl e =>
        cases i with
        | zero => exact Nat.not_lt_zero _ e
        | succ i =>
          have r := Nat.le_of_lt_succ e
          cases finite_horizon g a d H proof (j+1) with
          | inl stop =>
            have z := stop i r
            rw [lo,z] at l
            rw [revised,if_pos z] at b
            exact Nat.not_lt_of_ge l b
          | inr paid =>
            have u := Nat.le_trans paid (ascending a d g r)
            exact Nat.not_le_of_gt (Nat.le_trans u (Nat.le_add_right _ _)) l)

def boundedBuild (proof : ∀ i, Horizon g i (H i)) : {s : Nat → Bool // realizes a d g s} :=
  ⟨_,promise a d g _ (boundedDec g a d H proof),fun i =>
    sharp a d g _ (boundedDec g a d H proof) i (fun _ _ => True.intro)⟩

theorem stopDemoH (i : Nat) : Horizon exampleStop i 1 := by
  intro j l p
  have y : j = 1 := by
    unfold exampleStop at p
    split at p
    · assumption
    · exact False.elim (Nat.lt_irrefl _ p)
  subst j
  cases i with
  | zero => exact ⟨1,Nat.le_refl _,p⟩
  | succ i =>
    have z : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ l)
    subst i
    exact ⟨0,Nat.zero_le _,p⟩

#eval List.map (boundedBuild exampleStop 1 2 (fun _ => 1) stopDemoH).val (List.range 12)
#print axioms stopDemoH
#print axioms positive_sound
#print axioms exact_horizon
#print axioms dark_certificate
#print axioms stopOrHit
#print axioms sharp_horizon
#print axioms finite_horizon
#print axioms boundedDec
#print axioms boundedBuild
#eval checkGap (lateGap 12 1) 7 4
#eval checkGap (lateGap 12 1) 7 5
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
