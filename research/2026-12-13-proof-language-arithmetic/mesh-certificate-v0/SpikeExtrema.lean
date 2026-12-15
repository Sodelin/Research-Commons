import SpikePassive
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

namespace Binary
variable {B₀ : Nat → Prop} {s : Nat → Value}

namespace Wire
variable {w : Wire}

def update (R : Value → Value → Prop) [∀ x y, Decidable (R x y)]
    (flag : Bool) (x : Value) (old : Option Value) : Option Value :=
  if flag then
    match old with
    | none => some x
    | some y => if R x y then some y else some x
  else old

private instance (x y : Value) : Decidable (le x y) := by unfold le; exact inferInstance

structure Running where
  lo : Option Value
  hi : Option Value

def push (w : Wire) (n : Nat) (s : Running) : Running :=
  ⟨update le (w.l n) (w.a n) s.lo,
   update (fun x y => le y x) (w.r n) (w.b n) s.hi⟩

def summary (w : Wire) : Nat → Running
  | 0 => ⟨none,none⟩
  | n+1 => push w n (summary w n)

def Best (R : Value → Value → Prop) (f : Nat → Bool)
    (v : Nat → Value) (n : Nat) (s : Option Value) :=
  (∀ x, s=some x → ∃ i, i<n ∧ f i=true ∧ v i=x) ∧
  (∀ i, i<n → f i=true → ∃ x, s=some x ∧ R (v i) x)

private theorem noneBest (R : Value → Value → Prop) (f : Nat → Bool) (v : Nat → Value) :
    Best R f v 0 none :=
  ⟨fun _ h => (nomatch h),fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem advance {R : Value → Value → Prop} [∀ x y, Decidable (R x y)]
    (self : ∀ x, R x x) (swap : ∀ x y, ¬R x y → R y x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    {f : Nat → Bool} {v : Nat → Value} {s : Option Value} (b : Best R f v n s) :
    Best R f v (n+1) (update R (f n) (v n) s) := by
  have prev : ∀ x, s=some x → ∃ i, i<n+1 ∧ f i=true ∧ v i=x := by
    intro x e
    obtain ⟨i,u,t,a⟩ := b.1 x e
    exact ⟨i,Nat.lt_succ_of_lt u,t,a⟩
  unfold update
  split
  next h =>
    have choose : (∀ y, s=some y → R y (v n)) → Best R f v (n+1) (some (v n)) := by
      intro old
      constructor
      · intro x e
        exact ⟨n,Nat.lt_succ_self _,h,Option.some.inj e⟩
      intro i u t
      refine ⟨_,rfl,?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with e|l
      · rw [e];exact self _
      obtain ⟨y,g,p⟩ := b.2 _ l t
      exact tr _ _ _ p (old _ g)
    cases s with
    | none => exact choose (fun _ e => nomatch e)
    | some y =>
      change Best R f v (n+1) (if R (v n) y then some y else some (v n))
      split
      next a =>
        refine ⟨prev,?_⟩
        intro i u t
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with e|l
        · rw [e];exact ⟨y,rfl,a⟩
        exact b.2 _ l t
      next a =>
        apply choose
        intro z e
        rw [←Option.some.inj e]
        exact swap _ _ a
  next h =>
    refine ⟨prev,?_⟩
    intro i u t
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with e|l
    · exact False.elim (h (e ▸ t))
    exact b.2 _ l t

theorem extrema (w : Wire) (n : Nat) :
    Best le w.l w.a n (summary w n).lo ∧
    Best (fun x y => le y x) w.r w.b n (summary w n).hi := by
  induction n with
  | zero => exact ⟨noneBest _ _ _,noneBest _ _ _⟩
  | succ n ih =>
    exact ⟨advance (R:=le) (fun _ => refl _) (fun _ _ h => order (fun e => h (weak e)))
        (fun _ _ _ => FamilyFTC.trans) ih.1,
      advance (R:=fun x y => le y x) (fun _ => refl _) (fun _ _ h => order (fun e => h (weak e)))
        (fun _ _ _ a b => FamilyFTC.trans b a) ih.2⟩

def Narrow (k : Int) (s : Running) : Prop :=
  match s.lo,s.hi with
  | some x,some y => ¬Sep k x y
  | _,_ => False

instance test (k : Int) (s : Running) : Decidable (Narrow k s) := by
  unfold Narrow
  split <;> (try unfold RelationalTail.Sep) <;> exact inferInstance

theorem finished (d : Accepted w) (hk : 0<k) : ∃ n, Narrow k (summary w n) := by
  obtain ⟨l,u⟩ := (point d).left
  obtain ⟨h,v⟩ := (point d).right
  obtain ⟨p,q,⟨i,p',ip⟩,⟨j,q',jq⟩,r⟩ := CutMesh.narrow (point d).core u v hk
  let n := i+j+1
  obtain ⟨x,x',a⟩ := (extrema w n).1.2 i (Nat.lt_succ_of_le (Nat.le_add_right _ _)) ip
  obtain ⟨y,y',b⟩ := (extrema w n).2.2 j (Nat.lt_succ_of_le (Nat.le_add_left _ _)) jq
  refine ⟨n,?_⟩
  unfold Narrow
  rw [x',y']
  exact fun e => r (CutMesh.left hk (FamilyFTC.trans (weak p') a)
    (CutMesh.right hk (FamilyFTC.trans b (weak q')) e))

#print axioms push
#print axioms advance
#print axioms extrema
#print axioms test
#print axioms finished
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
