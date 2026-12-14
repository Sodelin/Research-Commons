import PanelTrim
set_option autoImplicit false
namespace FreeProofAction.PanelDesign
open SuffixSharp (Ready)
open SuffixCount (count)
open RadixPhase (Letter)
variable {n k j : Nat} {r d : Body}
variable (s : Ready r d j) (h : Nat)

structure Best (s : Ready r d j) (h : Nat) where
  size : Nat
  words : Fin size → List (Letter r)
  valid : UniquePlan s words h
  bound : size ≤ h*(count r d 0 j-1)
  least : ∀ m,∀ q : Fin m → List (Letter r),UniquePlan s q h → size≤m

def NoPlan (s : Ready r d j) (h : Nat) :=
  ∀ m,∀ q : Fin m → List (Letter r),¬UniquePlan s q h

inductive Verdict (s : Ready r d j) (h : Nat)
  | optimum (v : Best s h)
  | impossible (e : NoPlan s h)

def scan : (m t : Nat) → m+t=h*(count r d 0 j-1)+1 →
    (∀ k,k<m → ∀ q : Fin k → List (Letter r),¬UniquePlan s q h) → Verdict s h
  | m,0,e,prior => by
    apply Verdict.impossible
    intro k p g
    obtain ⟨n,l,q,u⟩ := cutoff s h p g
    exact prior n (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le l) (Nat.le_of_eq e.symm)) q u
  | m,t+1,e,prior => by
    match choose s h m with
    | .found p g =>
      exact .optimum ⟨m,p,g,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Nat.succ.inj e)),
        fun k q f=>Nat.le_of_not_gt (fun l=>prior k l q f)⟩
    | .empty g =>
      apply scan (m+1) t (by rw [Nat.succ_add];exact e)
      intro k l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with a|a
      · subst k;exact g
      exact prior _ a

def solve := scan s h 0 (h*(count r d 0 j-1)+1) (Nat.zero_add _)
  (fun _ l=>False.elim (Nat.not_lt_zero _ l))

def distinctWidth : Option Nat :=
  match solve s h with
  | .optimum v => some v.size
  | .impossible _ => none

theorem infeasible : distinctWidth s h=none ↔ NoPlan s h := by
  unfold distinctWidth
  split
  · next v _ => exact ⟨(fun g=>nomatch g),fun f=>False.elim (f _ _ v.valid)⟩
  · next e _ => exact ⟨fun _=>e,fun _=>rfl⟩

theorem feasible (m : Nat) : distinctWidth s h=some m ↔
    (∃ q : Fin m → List (Letter r), UniquePlan s q h) ∧
    ∀ k, ∀ p : Fin k → List (Letter r), UniquePlan s p h → m≤k := by
  unfold distinctWidth
  split
  · next v _ =>
    constructor
    · intro g
      have t := Option.some.inj g
      subst m
      exact ⟨⟨_,v.valid⟩,v.least⟩
    rintro ⟨⟨q,f⟩,g⟩
    exact congrArg some (Nat.le_antisymm (v.least m q f) (g _ _ v.valid))
  · next e _ =>
    constructor
    · intro g;nomatch g
    rintro ⟨⟨q,f⟩,_⟩
    exact False.elim (e _ _ f)

def cost (r d : Body) (h : Nat) := distinctWidth (SuffixPanel.compiled r d) h
#print axioms scan
#print axioms solve
#print axioms infeasible
#print axioms feasible
#print axioms cost
#eval (cost .x .x 7,cost .x (PrimeOrbit.body 1) 1,cost .x (PrimeOrbit.body 1) 2)
end FreeProofAction.PanelDesign
