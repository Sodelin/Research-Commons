import TurnFork
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site SameSite)
open CircleChart (Vertex UnitVertex)
open RealTurn (Circle Sample embed)
open TurnPair (det)
open MixedMesh (stage)
open TurnBranch (site actual eventName)
open CircleChoice (Input idle input scan base tip size)
variable {k : Int} {n i j : Nat} {b : Bool} {f : Nat → Option Bool} {c : Input}

open TurnBranch (LPO signal)

-- Explicit stock sampler, not merely existential supply at each precision.
def Tracked (n : Nat) (X : Vertices) :=
  ∃ F : Nat → Nat → Vertex, ∀ i, Frame n X (effort (stage i)) (F i)

def inputRow (c : Input) (i : Nat) : Nat → Vertex
  | 0 => west
  | 1 => south
  | _ => c.v (atLevel (precision (effort (stage i))))

theorem track (c : Input) : Tracked 2 (bend c) := by
  refine ⟨inputRow c,?_⟩
  intro i j _
  have h := ChartOrder.prec (effort_pos (stage i))
  cases j with
  | zero => exact RealTurn.fix (A:=west) rfl h
  | succ t =>
    cases t
    · exact RealTurn.fix (A:=south) rfl h
    exact TurnBranch.sample c h (atLevel_stage h)

theorem encode (P : Nat → Prop) (d : ∀ i, Decidable (P i)) :
    Joint 2 (bend (input (signal P d))) ↔ ∃ i, P i := by
  have cause {i : Nat} {b : Bool} (e : signal P d i = some b) : P i ∧ b=false := by
    unfold signal at e
    cases d i with
    | isTrue h => rw [if_pos h] at e;cases e;exact ⟨h,rfl⟩
    | isFalse h => rw [if_neg h] at e;cases e
  constructor
  · intro h
    obtain ⟨i,_,p⟩ := joint_event h
    exact ⟨i,(cause p).1⟩
  rintro ⟨i,p⟩
  have e : signal P d i=some false := if_pos p
  obtain ⟨j,b,h,g⟩ := CircleChoice.seen e
  have t := (cause g).2
  subst b
  exact (rational_iff (fun j _ => bend_circle _ j)).mpr (lower_joint h)

-- All yes/no conclusions here are in Prop. A negative answer is *not*
-- an oriented triangle or a finite certificate of exact opposition.
def BendDecision := ∀ f : Nat → Option Bool,
    Joint 2 (bend (input f)) ∨ ¬Joint 2 (bend (input f))

def AdjacentDecision := ∀ n X, Tracked n X → Loose n X → Joint n X ∨ ¬Joint n X

def JointDecision := ∀ n X, Tracked n X → (∀ i, i≤n → Circle (X i)) → Joint n X ∨ ¬Joint n X

theorem necessary (h : BendDecision) : LPO := by
  intro P d
  rcases h (signal P d) with p|p
  · exact .inl ((encode P d).mp p)
  exact .inr (fun i e => p ((encode P d).mpr ⟨i,e⟩))

theorem sufficient (l : LPO) : JointDecision := by
  rintro n X ⟨F,t⟩ c
  let test := fun i => (encloseAll n (stage i) (F i)).isSome
  rcases l (fun i => test i=true) (fun _ => inferInstance) with h|h
  · left
    obtain ⟨i,e⟩ := h
    unfold test at e
    cases r : encloseAll n (stage i) (F i) with
    | some u => exact (joint_iff c).mpr ⟨_,_,u,t i,r⟩
    | none => rw [r] at e;contradiction
  right
  intro p
  obtain ⟨m,g,f⟩ := encloseAll_eventual p
  obtain ⟨i,r⟩ := oneRep g
  have w : m≤stage i := by rw [r]; exact refl _
  apply h i
  unfold test
  rw [f (stage i) w (F i) (t i)]
  rfl

theorem bend_cost : BendDecision ↔ LPO :=
  ⟨necessary,fun l f => sufficient l 2 _ (track (input f)) (fun j _ => bend_circle _ j)⟩

theorem adjacent_cost : AdjacentDecision ↔ LPO :=
  ⟨fun h => necessary (fun f => h 2 _ (track _) (bend_loose f)),
    fun l n X f a => sufficient l n X f a.1⟩

theorem joint_cost : JointDecision ↔ LPO :=
  ⟨fun h => necessary (fun f => h 2 _ (track (input f)) (fun j _ => bend_circle _ j)),sufficient⟩

theorem no_prefix (F : Input → Bool)
    (h : ∀ f, F (input f)=true ↔ Joint 2 (bend (input f))) :
    ¬∃ n, ∀ c, TurnBranch.Prefix n c idle → F c=F idle := by
  rintro ⟨n,a⟩
  have e := (h (CircleChoice.event n false)).mpr
    ((rational_iff (fun j _ => bend_circle _ j)).mpr (fork n).2.1)
  have z := a (eventName n false) (TurnBranch.shared n false)
  exact no_joint ((h (fun _ => none)).mp (z.symm.trans e))

#print axioms track
#print axioms encode
#print axioms necessary
#print axioms sufficient
#print axioms bend_cost
#print axioms adjacent_cost
#print axioms joint_cost
#print axioms no_prefix
end TurnFlux
