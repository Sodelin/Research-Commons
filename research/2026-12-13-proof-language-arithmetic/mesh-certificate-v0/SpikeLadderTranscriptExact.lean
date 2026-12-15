import SpikeLadderTranscript
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic
















def raw (flag : Nat → Bool) (f a d : Nat) : List Entry :=
  (logged flag f a d).2.map (fun k=>(k,flag k))

def Faithful (flag : Nat → Bool) : List Entry → Prop
  | [] => True
  | (i,v)::xs => v=flag i ∧ Faithful flag xs

theorem honest_gen (flag : Nat → Bool) (f a d : Nat) (h : d≤f) :
    interpret f a d (raw flag f a d) = some (logged flag f a d).1 := by
  induction f generalizing a d with
  | zero =>
    cases d with
    | zero => rfl
    | succ d => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      let H := splitHalf d
      let p := a+H.1
      have z : H.1+H.2=d := split_sum d
      have fl := Nat.le_of_succ_le_succ h
      have l : H.1≤f := Nat.le_trans (z ▸ Nat.le_add_right _ _) fl
      have r : H.2≤f := Nat.le_trans (z ▸ Nat.le_add_left _ _) fl
      let v := if flag p=true then logged flag f a H.1 else logged flag f (p+1) H.2
      change interpret (f+1) a (d+1) ((p,flag p)::v.2.map (fun k=>(k,flag k))) = some v.1
      change (if p=p then (if flag p=true then interpret f a H.1 (v.2.map (fun k=>(k,flag k)))
        else interpret f (p+1) H.2 (v.2.map (fun k=>(k,flag k)))) else none) = some v.1
      rw [if_pos rfl]
      by_cases b : flag p=true
      · rw [if_pos b]
        have e : v=logged flag f a H.1 := if_pos b
        rw [e]
        exact ih a H.1 l
      rw [if_neg b]
      have e : v=logged flag f (p+1) H.2 := if_neg b
      rw [e]
      exact ih (p+1) H.2 r

theorem unique_transcript (flag : Nat → Bool) (f a d : Nat) (xs : List Entry) (k : Nat)
    (ok : interpret f a d xs = some k) (good : Faithful flag xs) :
    xs = raw flag f a d ∧ k=(logged flag f a d).1 := by
  induction f generalizing a d xs with
  | zero =>
    cases d with
    | zero =>
      cases xs with
      | nil => exact ⟨rfl,(Option.some.inj ok).symm⟩
      | cons => exact False.elim (Option.noConfusion ok)
    | succ => exact False.elim (Option.noConfusion ok)
  | succ f ih =>
    cases d with
    | zero =>
      cases xs with
      | nil => exact ⟨rfl,(Option.some.inj ok).symm⟩
      | cons => exact False.elim (Option.noConfusion ok)
    | succ d =>
      cases xs with
      | nil => exact False.elim (Option.noConfusion ok)
      | cons e xs =>
        obtain ⟨i,v⟩ := e
        let H := splitHalf d
        let p := a+H.1
        let z := if flag p=true then logged flag f a H.1 else logged flag f (p+1) H.2
        change (if i=p then if v=true then interpret f a H.1 xs
          else interpret f (p+1) H.2 xs else none)=some k at ok
        by_cases d₀ : i=p
        · rw [if_pos d₀] at ok
          have e : v=flag p := d₀ ▸ good.1
          rw [e] at ok
          change (i,v)::xs=(p,flag p)::z.2.map (fun k=>(k,flag k)) ∧ k=z.1
          by_cases b : flag p=true
          · rw [if_pos b] at ok
            have zz : z=logged flag f a H.1 := if_pos b
            rw [zz]
            have q := ih a H.1 xs ok good.2
            exact ⟨by rw [e,d₀,q.1]; rfl,q.2⟩
          rw [if_neg b] at ok
          have zz : z=logged flag f (p+1) H.2 := if_neg b
          rw [zz]
          have q := ih (p+1) H.2 xs ok good.2
          exact ⟨by rw [e,d₀,q.1]; rfl,q.2⟩
        rw [if_neg d₀] at ok
        exact False.elim (Option.noConfusion ok)

theorem exact_transcript (flag : Nat → Bool) (f a d : Nat) (xs : List Entry) (k : Nat)
    (fuel : d≤f) (good : Faithful flag xs) :
    interpret f a d xs = some k ↔ xs = raw flag f a d ∧ k=(logged flag f a d).1 :=
  ⟨fun h=>unique_transcript flag f a d xs k h good,
    fun h=>h.1.symm ▸ h.2.symm ▸ honest_gen flag f a d fuel⟩

#print axioms honest_gen
#print axioms unique_transcript
#print axioms exact_transcript
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
