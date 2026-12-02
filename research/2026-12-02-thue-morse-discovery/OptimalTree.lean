import OptimalDecode
set_option warningAsError true
open ThueMorseBits
namespace ResearchCommons.Discovery.OptimalTree
inductive Tree where
  | answer : Nat → Tree
  | ask : Nat → Tree → Tree → Tree

def output (f : Nat → Bool) : Tree → Nat
  | .answer x => x
  | .ask i a b => if f i then output f b else output f a

def labels : Tree → List Nat
  | .answer x => [x]
  | .ask _ a b => labels a ++ labels b

inductive Depth : Nat → Tree → Prop
  | answer (k x : Nat) : Depth k (.answer x)
  | ask {k i : Nat} {a b : Tree} : Depth k a → Depth k b → Depth (k+1) (.ask i a b)

theorem output_in_labels (f : Nat → Bool) (tr : Tree) : output f tr ∈ labels tr := by
  induction tr with
  | answer x => simp [output,labels]
  | ask i a b ia ib =>
    simp only [output,labels,List.mem_append]
    split
    · exact Or.inr ib
    · exact Or.inl ia

theorem labels_bound {d : Nat} {tr : Tree} (h : Depth d tr) : (labels tr).length ≤ 2^d := by
  induction h with
  | answer k x =>
    simp only [labels,List.length_cons,List.length_nil,Nat.zero_add]
    exact Nat.one_le_pow k 2 (by decide)
  | @ask k i a b ha hb ia ib =>
    simp only [labels,List.length_append,Nat.pow_succ]
    omega

theorem counting_lower (B d : Nat) (tr : Tree) (h : Depth d tr)
    (correct : ∀ x, x<B → output (fun i => t (x+i)) tr = x) :
    B ≤ 2^d := by
  have hsub : List.range B ⊆ labels tr := by
    intro x hx
    have hgood := output_in_labels (fun i => t (x+i)) tr
    rw [correct x (List.mem_range.mp hx)] at hgood
    exact hgood
  have hh := (List.nodup_range (n := B)).length_le_of_subset hsub
  rw [List.length_range] at hh
  exact Nat.le_trans hh (labels_bound h)

open ResearchCommons.Discovery.OptimalDecoded

def knownTree (p : Bool) : Nat → Nat → Tree
  | 0,u => .answer u
  | 1,u => .answer (2*u+(Bool.xor p (t u)).toNat)
  | j+2,u =>
    let Q := u+u%2
    let b := fun y => Bool.xor (Bool.xor p y) (Bool.xor (t u) (!t Q))
    .ask ((2*(Q-u)+1)*2^(j+1))
      (knownTree p (j+1) (2*u+(b false).toNat))
      (knownTree p (j+1) (2*u+(b true).toNat))

theorem knownTree_bound (p : Bool) (k u : Nat) : Depth (k-1) (knownTree p k u) := by
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    rcases k with (_|_|j)
    · exact Depth.answer _ _
    · exact Depth.answer _ _
    · have hk : j+2-1=(j+1-1)+1 := by omega
      rw [hk]
      exact Depth.ask (ih (j+1) (by omega) _) (ih (j+1) (by omega) _)

theorem knownTree_value (f : Nat → Bool) (p : Bool) (k u : Nat) :
    output f (knownTree p k u) = (decodeKnown f p k u).1 := by
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    rcases k with (_|_|j)
    · rfl
    · rfl
    · simp only [knownTree,output,decodeKnown]
      split
      · rename_i hy
        rw [show f ((2*(u+u%2-u)+1)*2^(j+1))=true from hy]
        apply ih (j+1) (by omega)
      · rename_i hy
        have hf : f ((2*(u+u%2-u)+1)*2^(j+1))=false := by
          cases h : f ((2*(u+u%2-u)+1)*2^(j+1)) <;> simp_all
        rw [hf]
        apply ih (j+1) (by omega)

def recoveryTree (k : Nat) : Tree :=
  if k=0 then .answer 0 else .ask 0 (knownTree false k 0) (knownTree true k 0)

theorem recoveryTree_bound (k : Nat) : Depth k (recoveryTree k) := by
  by_cases hk : k=0
  · simp [recoveryTree,hk,Depth.answer]
  · have hcost : k-1+1=k := by omega
    simp only [recoveryTree,hk,if_false]
    simpa only [hcost] using (Depth.ask (i := 0) (knownTree_bound false k 0) (knownTree_bound true k 0))

theorem recoveryTree_value (f : Nat → Bool) (k : Nat) :
    output f (recoveryTree k) = (recover f k).1 := by
  by_cases hk : k=0
  · simp [recoveryTree,recover,hk,output]
  · cases hf : f 0 <;> simp [recoveryTree,recover,hk,output,hf,knownTree_value]

theorem finite_optimal_iff (B k : Nat) :
    (∃ tr : Tree, Depth k tr ∧ ∀ x, x<B → output (fun i => t (x+i)) tr = x) ↔ B ≤ 2^k := by
  constructor
  · rintro ⟨tr,hd,hc⟩
    exact counting_lower B k tr hd hc
  · intro hb
    refine ⟨recoveryTree k, recoveryTree_bound k, ?_⟩
    intro x hx
    rw [recoveryTree_value,recover_spec x k (Nat.lt_of_lt_of_le hx hb)]

#print axioms counting_lower
#print axioms finite_optimal_iff
end ResearchCommons.Discovery.OptimalTree
