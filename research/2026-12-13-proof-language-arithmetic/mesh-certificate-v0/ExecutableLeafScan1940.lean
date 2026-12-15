import FiniteSquarefreeDecision1935
set_option autoImplicit false
namespace ExecutableLeafScan
open ModulusZone (Value)
open WindowSlope (le)
open PoleFixture (In)
open StepMesh (Grid ordered)
open RationalProgram (Form eval)
open SignedOrderCore (refl)
open Spike.Stack (transV)

inductive Hit where
  | zero (x : Value)
  | cross (x y : Value)

def crossing (f : Form) (x y : Value) : Prop :=
  ((eval f x).v < 0 ∧ 0 < (eval f y).v) ∨ (0 < (eval f x).v ∧ (eval f y).v < 0)

instance (f : Form) (x y : Value) : Decidable (crossing f x y) := by
  unfold crossing
  infer_instance

def leaf (f : Form) (x y : Value) : Option Hit :=
  if (eval f x).v = 0 then some (.zero x)
  else if (eval f y).v = 0 then some (.zero y)
  else if crossing f x y then some (.cross x y)
  else none

def find (f : Form) {m : Int} : {a b : Value} → Grid m a b → Option Hit
  | a,b,.leaf _ _ => leaf f a b
  | _,_,.join L R => (find f L).orElse (fun _=>find f R)

def Cert (f : Form) (a b : Value) : Hit → Prop
  | .zero x => In a b x ∧ (eval f x).v=0
  | .cross x y => In a b x ∧ In a b y ∧ le x y ∧ crossing f x y

private theorem enlarge {f : Form} {a b x y : Value} {h : Hit}
    (A : le a x) (B : le y b) (H : Cert f x y h) : Cert f a b h := by
  have up (t : Value) (I : In x y t) : In a b t := ⟨transV A I.1,transV I.2 B⟩
  cases h with
  | zero t => exact ⟨up t H.1,H.2⟩
  | cross u v => exact ⟨up u H.1,up v H.2.1,H.2.2⟩

theorem sound {f : Form} {m : Int} {a b : Value} (g : Grid m a b) {h : Hit}
    (H : find f g = some h) : Cert f a b h := by
  induction g with
  | @leaf a b o R =>
    change leaf f a b = some h at H
    unfold leaf at H
    split at H
    next p =>
      cases H
      exact ⟨⟨refl _,o⟩,p⟩
    next notA =>
      split at H
      next p =>
        cases H
        exact ⟨⟨o,refl _⟩,p⟩
      next notB =>
        split at H
        next p =>
          cases H
          exact ⟨⟨refl _,o⟩,⟨o,refl _⟩,o,p⟩
        next p => cases H
  | @join a b c L R il ir =>
    change (find f L).orElse (fun _=>find f R) = some h at H
    cases E : find f L with
    | none =>
      rw [E] at H
      exact enlarge (ordered L) (refl _) (ir H)
    | some t =>
      rw [E] at H
      exact enlarge (refl _) (ordered R) (il (E.trans H))

theorem complete {f : Form} {m : Int} {a b : Value} (g : Grid m a b)
    (H : GeneratedGridSigns.leafEvent f g) : ∃ t, find f g = some t := by
  induction g with
  | @leaf a b o R =>
    change (eval f a).v=0 ∨ (eval f b).v=0 ∨ crossing f a b at H
    change ∃ t, leaf f a b = some t
    unfold leaf
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    rename_i na nb nc
    exact False.elim ((H.resolve_left na).resolve_left nb |> nc)
  | @join a b c L R il ir =>
    change GeneratedGridSigns.leafEvent f L ∨ GeneratedGridSigns.leafEvent f R at H
    change ∃ t, (find f L).orElse (fun _=>find f R)=some t
    cases E : find f L with
    | some t => exact ⟨t,rfl⟩
    | none =>
      rcases H with H|H
      · obtain ⟨t,T⟩ := il H
        rw [E] at T
        cases T
      exact ir H

#print axioms sound
#print axioms complete
end ExecutableLeafScan
