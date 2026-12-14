import QuarterArcBridge
set_option autoImplicit false
namespace QuarterArcBridge

-- All values are supplied together without choosing a representative for
-- each rational. Extend one stock and rescale the earlier values.
theorem finite_stock (D : Nat → Int) (n : Nat) (K : Int) (hK : 0≤K)
    (pos : ∀ i, i<n → 0<D i) :
    ∃ Q : Int, 0<Q ∧ ∃ v : Nat → Int, ∀ i, i<n → 0≤v i ∧ D i*v i=K*Q := by
  induction n with
  | zero =>
    exact ⟨1,by decide,fun _ => 0,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨Q,hQ,v,hv⟩ := ih (fun i hi => pos i (by omega))
    have hn : 0<D n := pos n (by omega)
    refine ⟨Q*D n,Int.mul_pos hQ hn,fun i => if i=n then K*Q else v i*D n,?_⟩
    intro i hi
    if e : i=n then
      subst i
      simp only [if_pos rfl, if_true]
      exact ⟨Int.mul_nonneg hK (Int.le_of_lt hQ),
        by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]⟩
    else
      obtain ⟨a,b⟩ := hv i (by omega)
      simp only [if_neg e]
      exact ⟨Int.mul_nonneg a (Int.le_of_lt hn),
        by rw [←Int.mul_assoc,b,Int.mul_assoc]⟩

theorem speed_receipts_exist (nodes : Nat → Int) (n : Nat) (d : Int) (hd : 0<d) :
    ∃ Q : Int, 0<Q ∧ ∃ speed : Nat → Int,
      ∀ i, i≤n → SpeedReceipt d Q (nodes i) (speed i) := by
  have dp : 0<d*d := Int.mul_pos hd hd
  have h (i : Nat) (_ : i<n+1) : 0<den d (nodes i) := by
    apply Int.add_pos_of_pos_of_nonneg dp
    if e : 0≤nodes i then exact Int.mul_nonneg e e
    else
      have en : nodes i≤0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos en en
  obtain ⟨Q,hQ,v,hv⟩ := finite_stock (fun i => den d (nodes i)) (n+1) (2*(d*d))
    (Int.mul_nonneg (by decide) (Int.le_of_lt dp)) h
  exact ⟨Q,hQ,v,fun i hi => hv i (by omega)⟩

theorem inhabited_arc_bracket (nodes : Nat → Int) (n : Nat) (d H : Int)
    (hd : 0<d) (first : nodes 0=0) (last : nodes n=d)
    (nonneg : ∀ i, i<n → 0≤nodes i)
    (ord : ∀ i, i<n → nodes i≤nodes (i+1))
    (mesh : ∀ i, i<n → nodes (i+1)-nodes i≤H) :
    ∃ Q : Int, 0<Q ∧ ∃ speed : Nat → Int,
      (∀ i, i≤n → SpeedReceipt d Q (nodes i) (speed i)) ∧
      upper (fun i => nodes (i+1)-nodes i) speed n-
      lower (fun i => nodes (i+1)-nodes i) speed n ≤ H*Q := by
  obtain ⟨Q,hQ,v,hv⟩ := speed_receipts_exist nodes n d hd
  exact ⟨Q,hQ,v,hv,actual_bracket nodes v n d Q H hd first last nonneg ord mesh hv⟩

#print axioms finite_stock
#print axioms speed_receipts_exist
#print axioms inhabited_arc_bracket
end QuarterArcBridge
