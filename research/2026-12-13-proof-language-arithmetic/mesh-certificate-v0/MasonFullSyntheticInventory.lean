import MasonThreeOwnerBudget1225
import MasonIntegerCenter
set_option autoImplicit false
namespace CoefficientPole.FullSyntheticInventory
open IntegerSynthetic IntegerCenter ThreeOwnerBudget
open IntegerDegree (Degree Bound)
open ListDegree (coefficients)

def bump (rs : List RootSpec) : List RootSpec := rs.map (fun s=>(s.1,s.2+1))

theorem bump_weight (rs : List RootSpec) : weight (bump rs)=weight rs+rs.length := by
  induction rs with
  | nil => rfl
  | cons s rs ih =>
    change (s.2+1)+weight (bump rs)=s.2+weight rs+(rs.length+1)
    rw [ih,Nat.add_right_comm s.2 1,Nat.add_assoc s.2 (weight rs+rs.length) 1,
      Nat.add_assoc (weight rs) rs.length 1,Nat.add_assoc s.2 (weight rs) (rs.length+1)]

private theorem append_weight (rs ss : List RootSpec) : weight (rs++ss)=weight rs+weight ss := by
  induction rs with
  | nil => exact (Nat.zero_add _).symm
  | cons s rs ih =>
    change s.2+weight (rs++ss)=s.2+weight rs+weight ss
    rw [ih,Nat.add_assoc]

private theorem append_length (a b : List RootSpec) : (a++b).length=a.length+b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons u a ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

private theorem empty_quotient (rs : List Int) : quotientRow rs []=[] := by
  induction rs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem reconstruct_terminal {rs p : List Int} (h : RootChain rs p)
    (live : quotientRow rs p≠[]) : rebuildChain rs (quotientRow rs p)=p := by
  induction h with
  | empty => rfl
  | @step r rs p root next ih =>
    have need : quotientRow rs (divide r p).2≠[] := live
    change rebuild r 0 (rebuildChain rs (quotientRow rs (divide r p).2))=p
    rw [ih need]
    cases p with
    | nil =>
      exact False.elim (live (empty_quotient (r::rs)))
    | cons x xs =>
      have h₀ : (divide r (x::xs)).1=0 := (remainder _ _).symm.trans root
      rw [←h₀]
      exact rebuild_divide r x xs

theorem rebuild_degree (r b : Int) (q : List Int) (n : Nat)
    (d : Degree (coefficients q) n) : Degree (coefficients (rebuild r b q)) (n+1) := by
  constructor
  · intro k hi
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ k =>
      have g := Nat.lt_of_succ_lt_succ hi
      rw [tail_rebuild,d.1 k g,d.1 (k+1) (Nat.lt_trans g (Nat.lt_succ_self k)),Int.mul_zero,PairArithmetic.diag]
  · rw [tail_rebuild,d.1 (n+1) (Nat.lt_succ_self n),Int.mul_zero,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
    exact d.2

theorem rebuildChain_degree (rs q : List Int) (n : Nat) (d : Degree (coefficients q) n) :
    Degree (coefficients (rebuildChain rs q)) (n+rs.length) := by
  induction rs with
  | nil => exact d
  | cons r rs ih => exact rebuild_degree r 0 _ _ ih

structure Full (rs : List RootSpec) (p : List Int) : Prop where
  chain : RootChain (roster (bump rs)) p
  terminal : ∃ k : Int, quotientRow (roster (bump rs)) p=[k] ∧ k≠0

theorem full_degree {rs : List RootSpec} {p : List Int} (h : Full rs p) :
    Degree (coefficients p) (weight rs+rs.length) := by
  obtain ⟨k,eq,nz⟩ := h.terminal
  have live : quotientRow (roster (bump rs)) p≠[] := by
    intro z; exact List.noConfusion (eq.symm.trans z)
  have recon := reconstruct_terminal h.chain live
  rw [eq] at recon
  have const : Degree (coefficients [k]) 0 := by
    refine ⟨?_,nz⟩
    intro m hi
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ m => rfl
  have h₀ := rebuildChain_degree (roster (bump rs)) [k] 0 const
  rw [Nat.zero_add,roster_weight,bump_weight,recon] at h₀
  exact h₀

private theorem unique_degree {p : List Int} {i j : Nat}
    (a : Degree (coefficients p) i) (b : Degree (coefficients p) j) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_lt (fun h=>a.2 (b.1 i h)))
    (Nat.le_of_not_lt (fun h=>b.2 (a.1 j h)))

theorem complete_from_terminals (a b c : List Int) (ra rb rc : List RootSpec) (i j d : Nat)
    (pa : Degree (coefficients a) (i+1)) (pb : Degree (coefficients b) (j+1))
    (pc : Degree (coefficients c) d) (fa : Full ra a) (fb : Full rb b) (fc : Full rc c) :
    weight (ra++rb++rc)+(ra++rb++rc).length=(i+j+1)+(d+1) := by
  have a₀ := unique_degree (full_degree fa) pa
  have b₀ := unique_degree (full_degree fb) pb
  have c₀ := unique_degree (full_degree fc) pc
  rw [append_weight,append_weight,append_length,append_length]
  calc
    (weight ra+weight rb+weight rc)+(ra.length+rb.length+rc.length)=
      ((weight ra+weight rb)+(ra.length+rb.length))+(weight rc+rc.length) := by
        rw [Nat.add_assoc _ (weight rc),←Nat.add_assoc (weight rc),
          Nat.add_comm (weight rc) (ra.length+rb.length),Nat.add_assoc (ra.length+rb.length),
          ←Nat.add_assoc (weight ra+weight rb)]
    _=((weight ra+ra.length)+(weight rb+rb.length))+(weight rc+rc.length) := by
        rw [Nat.add_assoc (weight ra) (weight rb),←Nat.add_assoc (weight rb) (ra.length),
          Nat.add_comm (weight rb) (ra.length),Nat.add_assoc (ra.length) (weight rb),
          ←Nat.add_assoc (weight ra)]
    _=(i+1)+(j+1)+d := by rw [a₀,b₀,c₀]
    _=(i+j+1)+(d+1) := by
      change ((i+1)+j+1)+d=(i+j+1)+(d+1)
      rw [Nat.add_right_comm i 1 j]
      exact Nat.add_right_comm (i+j+1) 1 d

theorem bound_from_terminals (a b c : List Int) (ra rb rc : List RootSpec) (i j d : Nat)
    (pa : Degree (coefficients a) (i+1)) (pb : Degree (coefficients b) (j+1))
    (pc : Degree (coefficients c) d) (fa : Full ra a) (fb : Full rb b) (fc : Full rc c)
    (relation : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (distinct : (ra++rb++rc).Pairwise (fun u v=>u.1≠v.1))
    (owner : ∀ z,z∈ra++rb++rc → Owner a b c z) {z : RootSpec} (present : z∈ra++rb++rc) :
    d<(ra++rb++rc).length :=
  complete_inventory_degree a b c _ i j d pa.1 pb.1 relation distinct owner present
    (complete_from_terminals a b c ra rb rc i j d pa pb pc fa fb fc)

#print axioms reconstruct_terminal
#print axioms rebuild_degree
#print axioms full_degree
#print axioms complete_from_terminals
#print axioms bound_from_terminals
end CoefficientPole.FullSyntheticInventory

