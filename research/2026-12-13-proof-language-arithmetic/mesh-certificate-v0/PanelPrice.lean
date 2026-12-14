import PanelBalanced
set_option autoImplicit false
namespace FreeProofAction.PanelDesign
open SuffixSharp (Ready)
open SuffixCount (count)
variable {r d : Body} {j : Nat}

def halves : Nat → Nat × Nat
  | 0 => (0,0)
  | h+1 => let t := halves h; (t.2,t.1+1)

theorem split_ok (h : Nat) :
    let t := halves h
    t.1+t.2=h ∧ t.1≤t.2 ∧ t.2≤t.1+1 := by
  induction h with
  | zero => exact ⟨rfl,Nat.le_refl _,Nat.zero_le _⟩
  | succ h ih =>
    obtain ⟨e,l,g⟩ := ih
    exact ⟨congrArg Nat.succ ((Nat.add_comm ..).trans e),g,Nat.succ_le_succ l⟩

def common (r d : Body) : Decidable (RadixReader.Coprime r d) :=
  bodyEq _ _

def fast (r d : Body) (j h : Nat) : Option Nat :=
  if count r d 0 j≤1 then some 0
  else if h=0 then some 0
  else if h=1 then some (count r d 0 j-1)
  else if @Decidable.decide (RadixReader.Coprime r d) (common r d) then
    let t := halves h
    some (t.1+t.2*(count r d 0 j-1))
  else none

theorem fast_ok (s : Ready r d j) (h : Nat) : distinctWidth s h=fast r d j h := by
  letI := common r d
  unfold fast
  split
  · next t => exact trivial_cost s t h
  next non =>
    split
    · next e => subst h;exact zero_cost s
    next z =>
      split
      · next e => subst h;exact unit_cost s
      next o =>
        split
        · next g =>
          obtain ⟨e,l,q⟩ := split_ok h
          exact (congrArg (distinctWidth s) e.symm).trans
            (balanced_cost s (of_decide_eq_true g) (Nat.lt_of_not_ge non) _ _ l q)
        next ng =>
          apply no_distinct s (fun c=>ng (decide_eq_true c))
          exact Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero z) (Ne.symm o)

def price (r d : Body) (h : Nat) := fast r d (SuffixSharp.depth r d) h

theorem direct (r d : Body) (h : Nat) : price r d h=cost r d h :=
  (fast_ok (SuffixPanel.compiled r d) h).symm

#print axioms halves
#print axioms split_ok
#print axioms fast
#print axioms fast_ok
#print axioms direct

#eval let bill := fun b n h=>price (PrimeOrbit.body (b-2)) (PrimeOrbit.body (n-1)) h
      (bill 2 1 7,bill 2 3 2,bill 2 3 3,bill 10 12 1,bill 10 12 2,bill 10 7 5)
end FreeProofAction.PanelDesign
