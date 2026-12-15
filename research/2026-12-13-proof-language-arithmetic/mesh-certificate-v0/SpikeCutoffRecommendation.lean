import SpikeCutoffQuery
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









namespace Recommendation
private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

private theorem cancel {a l r : Nat} (h : a+l=a+r) : l=r := by
  induction a with
  | zero => exact (Nat.zero_add l).symm.trans (h.trans (Nat.zero_add r))
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem arbitrary_split (xs : List Entry) (hi p : Nat) (a : Lower xs≤p) (b : p≤hi) :
    let l := p-Lower xs
    let r := hi-p
    pivot xs l=p ∧ l+r=hi-Lower xs := by
  have l := width_exact a
  have h := width_exact b
  have v := width_exact (Nat.le_trans a b)
  exact ⟨l,cancel ((Nat.add_assoc _ _ _).symm.trans ((congrArg (fun x=>x+(hi-p)) l).trans (h.trans v.symm)))⟩

private theorem right_nonzero (d : Nat) (h : 0<d) : 0<(splitHalf d).2 := by
  let H := splitHalf d
  exact Nat.zero_lt_of_ne_zero (fun z=>by
    have l : H.1=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (split_order d).1 (Nat.le_of_eq z))
    have w : H.1+H.2=d := split_sum d
    rw [l,z] at w
    exact Nat.not_lt_zero _ (w.symm ▸ h))

structure Query (xs : List Entry) (hi : Nat) where
  atIndex : Nat
  yes : List Nat
  no : List Nat
  lower : Lower xs≤atIndex
  upper : atIndex<hi
  yes_exact : ∀ k, k∈yes ↔ Fits k ((atIndex,true)::xs)
  no_exact : ∀ k, k∈no ↔ Fits k ((atIndex,false)::xs)
  yes_possible : Fits (Lower xs) ((atIndex,true)::xs)
  no_possible : Fits (atIndex+1) ((atIndex,false)::xs)
  worst : no.length≤yes.length
  minimax : ∀ j, Lower xs≤j → j≤hi →
    yes.length ≤ (branches xs (j-Lower xs) (hi-j)).1.length ∨
    yes.length ≤ (branches xs (j-Lower xs) (hi-j)).2.length

def recommend (xs : List Entry) (hi : Nat) (u : Upper xs=some hi) (a : Lower xs<hi) : Query xs hi := by
  let l := Lower xs
  let d := hi-l
  let h := splitHalf d
  let p := pivot xs h.1
  have s : h.1+h.2=d := split_sum d
  have f : l+d=hi := width_exact (Nat.le_of_lt a)
  have q : 0<d := by
    apply Nat.zero_lt_of_ne_zero
    intro z
    have t := f
    rw [show d=0 from z] at t
    exact Nat.ne_of_lt a t
  have nz := right_nonzero d q
  have t : p<hi := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left nz h.1)
      (Nat.le_of_eq s)) l) (Nat.le_of_eq f)
  have e := fun k=>balanced_exact xs hi k u (Nat.le_of_lt a)
  have hyes : Fits l ((p,true)::xs) :=
    (e l).1.mp ((run_range l (h.1+1) l).mpr ⟨Nat.le_refl _,Nat.lt_of_le_of_lt (Nat.le_add_right l h.1) (Nat.lt_succ_self _)⟩)
  have hno : Fits (p+1) ((p,false)::xs) :=
    (e (p+1)).2.mp ((run_range (p+1) h.2 (p+1)).mpr ⟨Nat.le_refl _,Nat.add_lt_add_left nz _⟩)
  have c := balanced_minimax xs hi h.1 h.2 s
  exact ⟨p,(balanced xs hi).2.1,(balanced xs hi).2.2,Nat.le_add_right _ _,t,
    fun k=>(e k).1,fun k=>(e k).2,hyes,hno,Nat.le_trans c.2.1 (Nat.le_of_eq c.1.symm),
    fun j b d=> ((balanced_minimax xs hi (j-Lower xs) (hi-j) (arbitrary_split xs hi j b d).2).2.2).elim
      (fun p=>.inl (Nat.le_trans (Nat.le_of_eq c.1) p))
      (fun p=>.inr (Nat.le_trans (Nat.le_of_eq c.1) p))⟩

#print axioms arbitrary_split
#print axioms recommend
end Recommendation
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
