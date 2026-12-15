import MasonIntegerCenter
set_option autoImplicit false
namespace CoefficientPole.IntegerCenter
open IntegerSynthetic (eval divide rebuild_divide quotientRow RootChain checkChain checkChain_exact)
open SignedOrderCore PairArithmetic
open ListDegree (coefficients)
open IntegerVanishing (ExactOrder)
open IntegerHost (rules)

def centered (s : Int) (p : List Int) : Series Int := coefficients (recenter s p)

theorem center_head (s : Int) (p : List Int) : centered s p 0=eval s p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change coefficients (IntegerSynthetic.rebuild (-s) a (recenter s p)) 0=a+s*eval s p
    rw [head_rebuild]
    change a-(-s)*centered s p 0=a+s*eval s p
    rw [ih,Int.sub_eq_add_neg,timesComm (-s),timesNeg,Int.neg_neg,timesComm (eval s p) s]

theorem center_divide_cons (s a : Int) (p : List Int) :
    recenter s (a::p)=(divide s (a::p)).1::recenter s (divide s (a::p)).2 := by
  have h := same_root s (divide s (a::p)).1 (divide s (a::p)).2
  rw [rebuild_divide] at h
  exact h

theorem centered_tail (s : Int) (p : List Int) (n : Nat) :
    centered s p (n+1)=centered s (divide s p).2 n := by
  cases p with
  | nil => rfl
  | cons a p =>
    unfold centered
    rw [center_divide_cons]
    rfl

theorem terminal_eval (s : Int) (p : List Int) (n : Nat) :
    centered s p n=eval s (quotientRow (List.replicate n s) p) := by
  induction n generalizing p with
  | zero => exact center_head s p
  | succ n ih =>
    exact (centered_tail s p n).trans (ih (divide s p).2)

theorem prefix_iff_chain (s : Int) (p : List Int) (n : Nat) :
    Vanish rules (centered s p) n ↔ RootChain (List.replicate n s) p := by
  induction n generalizing p with
  | zero => exact ⟨fun _=>.empty p,fun _ k h=>False.elim (Nat.not_lt_zero k h)⟩
  | succ n ih =>
    change Vanish rules (centered s p) (n+1) ↔ RootChain (s::List.replicate n s) p
    constructor
    · intro h
      have root := (center_head s p).symm.trans (h 0 (Nat.zero_lt_succ n))
      have tail : Vanish rules (centered s (divide s p).2) n :=
        fun j e=>(centered_tail s p j).symm.trans (h (j+1) (Nat.succ_lt_succ e))
      exact .step root ((ih _).mp tail)
    · intro w k h
      cases w with
      | step root tail =>
        cases k with
        | zero => exact (center_head s p).trans root
        | succ k =>
          exact (centered_tail s p k).trans (((ih _).mpr tail) k (Nat.lt_of_succ_lt_succ h))

theorem checker_prefix (s : Int) (p : List Int) (n : Nat) :
    checkChain (List.replicate n s) p=true ↔ Vanish rules (centered s p) n :=
  (checkChain_exact _ _).trans (prefix_iff_chain s p n).symm

theorem first_iff_terminal (s : Int) (p : List Int) (n : Nat) :
    ExactOrder (centered s p) n ↔
      RootChain (List.replicate n s) p ∧ eval s (quotientRow (List.replicate n s) p)≠0 := by
  have h := terminal_eval s p n
  exact ⟨fun z=>⟨(prefix_iff_chain s p n).mp z.1,fun e=>z.2 (h.trans e)⟩,
    fun z=>⟨(prefix_iff_chain s p n).mpr z.1,fun e=>z.2 (h.symm.trans e)⟩⟩

theorem first_iff_stops (s : Int) (p : List Int) (n : Nat) :
    ExactOrder (centered s p) n ↔
      RootChain (List.replicate n s) p ∧ ¬RootChain (List.replicate (n+1) s) p := by
  constructor
  · intro z
    refine ⟨(prefix_iff_chain s p n).mp z.1,?_⟩
    intro h
    exact z.2 (((prefix_iff_chain s p (n+1)).mpr h) n (Nat.lt_succ_self n))
  · intro z
    refine ⟨(prefix_iff_chain s p n).mpr z.1,?_⟩
    intro h
    apply z.2
    apply (prefix_iff_chain s p (n+1)).mp
    intro k le
    by_cases lo : k<n
    · exact ((prefix_iff_chain s p n).mpr z.1) k lo
    · have e : k=n := Nat.le_antisymm (Nat.le_of_lt_succ le) (Nat.le_of_not_lt lo)
      exact e.symm ▸ h

#print axioms center_head
#print axioms centered_tail
#print axioms terminal_eval
#print axioms prefix_iff_chain
#print axioms checker_prefix
#print axioms first_iff_terminal
#print axioms first_iff_stops
end CoefficientPole.IntegerCenter

