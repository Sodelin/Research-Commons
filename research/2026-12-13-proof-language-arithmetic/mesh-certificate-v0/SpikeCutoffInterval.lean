import SpikeCutoffInformation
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

























namespace CutoffInformation

def maxN (a b : Nat) := if a≤b then b else a
def lowerUpper (i : Nat) : Option Nat → Option Nat
  | none => some i
  | some j => some (if i≤j then i else j)

def Lower : List Entry → Nat
  | [] => 0
  | (i,true)::xs => Lower xs
  | (i,false)::xs => maxN (i+1) (Lower xs)

def Upper : List Entry → Option Nat
  | [] => none
  | (i,true)::xs => lowerUpper i (Upper xs)
  | (_,false)::xs => Upper xs

def BoundAbove (k : Nat) : Option Nat → Prop
  | none => True
  | some hi => k≤hi

private theorem max_spec (i j k : Nat) : maxN i j ≤ k ↔ i≤k ∧ j≤k := by
  unfold maxN
  by_cases h : i≤j
  · rw [if_pos h]
    exact ⟨fun q=>⟨Nat.le_trans h q,q⟩,And.right⟩
  rw [if_neg h]
  exact ⟨fun q=>⟨q,Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h)) q⟩,And.left⟩

private theorem min_spec (i k : Nat) (o : Option Nat) :
    BoundAbove k (lowerUpper i o) ↔ k≤i ∧ BoundAbove k o := by
  cases o with
  | none => exact ⟨fun h=>⟨h,True.intro⟩,And.left⟩
  | some j =>
    change k ≤ (if i≤j then i else j) ↔ k≤i ∧ k≤j
    by_cases h : i≤j
    · rw [if_pos h]; exact ⟨fun q=>⟨q,Nat.le_trans q h⟩,And.left⟩
    rw [if_neg h]; exact ⟨fun q=>⟨Nat.le_trans q (Nat.le_of_lt (Nat.lt_of_not_ge h)),q⟩,And.right⟩

private theorem mem_split {x y : Entry} {xs : List Entry} (h : x ∈ y::xs) :
    x=y ∨ x∈xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem fits_cons (k : Nat) (i : Nat) (b : Bool) (xs : List Entry) :
    Fits k ((i,b)::xs) ↔ (b=true ↔ k≤i) ∧ Fits k xs :=
  ⟨fun h=>⟨h _ (List.Mem.head _),fun e m=>h e (List.Mem.tail _ m)⟩,
   fun h e m=>(mem_split m).elim (fun a=>a.symm ▸ h.1) (fun a=>h.2 e a)⟩

theorem interval_exact (k : Nat) (xs : List Entry) :
    Fits k xs ↔ Lower xs≤k ∧ BoundAbove k (Upper xs) := by
  induction xs with
  | nil => exact ⟨fun _=>⟨Nat.zero_le _,True.intro⟩,fun _ _ h=>False.elim (List.not_mem_nil h)⟩
  | cons z xs ih =>
    obtain ⟨i,v⟩ := z
    apply (fits_cons k i v xs).trans
    cases v with
    | true =>
      refine ⟨fun h=>?_,fun h=>?_⟩
      · have t := ih.mp h.2
        exact ⟨t.1,(min_spec i k _).mpr ⟨h.1.mp rfl,t.2⟩⟩
      have a := (min_spec i k _).mp h.2
      exact ⟨⟨fun _=>a.1,fun _=>rfl⟩,ih.mpr ⟨h.1,a.2⟩⟩
    | false =>
      refine ⟨fun h=>?_,fun h=>?_⟩
      · have t := ih.mp h.2
        exact ⟨(max_spec (i+1) (Lower xs) k).mpr
          ⟨Nat.lt_of_not_ge (fun q=>Bool.noConfusion (h.1.mpr q)),t.1⟩,t.2⟩
      have a := (max_spec (i+1) (Lower xs) k).mp h.1
      exact ⟨⟨fun g=>False.elim (Bool.noConfusion g),fun g=>False.elim (Nat.not_lt_of_ge g a.1)⟩,
        ih.mpr ⟨a.2,h.2⟩⟩

theorem lower_read (xs : List Entry) :
    Lower xs=0 ∨ ∃ i, (i,false)∈xs ∧ Lower xs=i+1 := by
  induction xs with
  | nil => exact .inl rfl
  | cons z xs ih =>
    obtain ⟨i,b⟩ := z
    have move (z : ∃ j, (j,false)∈xs ∧ Lower xs=j+1) :
        ∃ j, (j,false)∈((i,b)::xs) ∧ Lower xs=j+1 :=
      z.elim (fun j h=>⟨j,List.Mem.tail _ h.1,h.2⟩)
    cases b with
    | true => exact ih.elim Or.inl (fun z=>.inr (move z))
    | false =>
      change maxN (i+1) (Lower xs)=0 ∨ ∃ j, (j,false)∈((i,false)::xs) ∧ maxN (i+1) (Lower xs)=j+1
      unfold maxN
      by_cases h : i+1 ≤ Lower xs
      · rw [if_pos h]
        exact ih.elim Or.inl (fun z=>.inr (move z))
      rw [if_neg h]
      exact .inr ⟨i,List.Mem.head _,rfl⟩

theorem upper_read (xs : List Entry) (i : Nat) (h : Upper xs=some i) : (i,true)∈xs := by
  induction xs generalizing i with
  | nil => exact False.elim (Option.noConfusion h)
  | cons z xs ih =>
    obtain ⟨j,b⟩ := z
    cases b with
    | false => exact List.Mem.tail _ (ih i h)
    | true =>
      change lowerUpper j (Upper xs) = some i at h
      cases e : Upper xs with
      | none =>
        rw [e] at h
        have q : j=i := Option.some.inj h
        exact q ▸ List.Mem.head xs
      | some k =>
        rw [e] at h
        change some (if j≤k then j else k)=some i at h
        by_cases p : j≤k
        · rw [if_pos p] at h
          have q : j=i := Option.some.inj h
          exact q ▸ List.Mem.head xs
        rw [if_neg p] at h
        have q : k=i := Option.some.inj h
        exact List.Mem.tail _ (ih i (q ▸ e))

theorem empty_iff_conflict (xs : List Entry) :
    (¬ ∃ k,Fits k xs) ↔
    ∃ lo hi, (lo,false)∈xs ∧ (hi,true)∈xs ∧ hi≤lo := by
  constructor
  · intro h
    let j := Lower xs
    have g : ¬BoundAbove j (Upper xs) :=
      fun a=>h ⟨j,(interval_exact j xs).mpr ⟨Nat.le_refl _,a⟩⟩
    cases e : Upper xs with
    | none => exact False.elim (g (e.symm ▸ True.intro))
    | some i =>
      have r : i<Lower xs := Nat.lt_of_not_ge (fun z=>g (e.symm ▸ z))
      have a := upper_read xs i e
      cases lower_read xs with
      | inl z => exact False.elim (Nat.not_lt_zero _ (z ▸ r))
      | inr z =>
        obtain ⟨l,w,q⟩ := z
        exact ⟨l,i,w,a,Nat.le_of_lt_succ (Nat.lt_of_lt_of_le r (Nat.le_of_eq q))⟩
  rintro ⟨lo,hi,l,r,z⟩ ⟨k,f⟩
  exact Bool.noConfusion ((f (lo,false) l).mpr (Nat.le_trans ((f (hi,true) r).mp rfl) z))

#print axioms interval_exact
#print axioms lower_read
#print axioms upper_read
#print axioms empty_iff_conflict
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
