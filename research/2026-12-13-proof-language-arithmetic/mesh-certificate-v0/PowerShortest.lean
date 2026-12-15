import PowerCircuit
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs : List (Claim n)}

def Shortest (ts : List (Claim n)) (bs : List Bool) :=
  checkMask n (ts.map pack) bs=true ∧ ∀ cs,checkMask n (ts.map pack) cs=true → weight bs≤weight cs

/-- Keep exactly the original occurrences flagged true, even for duplicate rows. -/
def picked : List (Claim n) → List Bool → List (Claim n)
  | a::xs,true::bs => a::picked xs bs
  | _::xs,false::bs => picked xs bs
  | _,_ => []

theorem picked_exact (ts : List (Claim n)) (bs : List Bool) (l : bs.length=ts.length) :
    (picked ts bs).Sublist ts ∧ (picked ts bs).length=weight bs ∧
    sumMask n ((picked ts bs).map pack) (List.replicate (picked ts bs).length true)
      =sumMask n (ts.map pack) bs := by
  induction ts generalizing bs with
  | nil => cases bs with
    | nil => exact ⟨.slnil,rfl,rfl⟩
    | cons _ _ => contradiction
  | cons a ts ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨p,v,h⟩ := ih bs (Nat.succ.inj l)
      cases b with
      | false => exact ⟨.cons a p,v,h⟩
      | true =>
        refine ⟨.cons₂ a p,congrArg Nat.succ v,?_⟩
        rw [picked,List.length_cons,List.replicate_succ]
        exact congrArg (plus (pack a)) h

private theorem binarySub (s : rs.Sublist ts) (b : Binary ts) : Binary rs :=
  fun a m=>b a (s.subset m)

theorem optimal_core (s : rs.Sublist ts) (b : Binary ts) (bad : ∀ f,¬Fits rs f)
    (lo : ∀ k, OriginalBudget ts k → rs.length≤k) : Circuit rs := by
  refine ⟨bad,?_⟩
  intro us p l
  have d := binarySub (p.trans s) b
  cases e : decideSource us d with
  | inl f => exact ⟨f,(branches us d).1 _ e⟩
  | inr bs => exact False.elim (Nat.not_le_of_lt l
      (lo _ ⟨us,p.trans s,Nat.le_refl _,check_sound _ d _ bs.property⟩))

theorem Shortest.circuit (b : Binary ts) (bs : List Bool) (h : Shortest ts bs) :
    Circuit (picked ts bs) ∧ weight bs≤n+1 ∧
    ∀ cs,checkMask n ((picked ts bs).map pack) cs=true ↔ cs=List.replicate (weight bs) true := by
  obtain ⟨p,l,v⟩ := picked_exact ts bs (clash_derived bs h.1).1
  have d := binarySub p b
  have m (xs : List (Claim n)) : (xs.map pack).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  have r (k) : (List.replicate k true).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.length_cons,ih]
  have a := h.1
  have c : checkMask n ((picked ts bs).map pack) (List.replicate (picked ts bs).length true)=true := by
    unfold checkMask at a ⊢
    rw [v,m,r,decide_eq_true rfl]
    rw [m,(clash_derived bs h.1).1,decide_eq_true rfl] at a
    exact a
  have low (k) (q : OriginalBudget ts k) : (picked ts bs).length≤k := by
    obtain ⟨cs,u,w⟩ := (support_exact ts b k).mp q
    rw [l]
    exact Nat.le_trans (h.2 cs u) w
  have g := optimal_core p b (check_sound _ d _ c) low
  refine ⟨g,?_,?_⟩
  · rw [←l]
    exact low _ (small_core ts b (check_sound _ b _ h.1))
  · intro cs
    rw [←l]
    exact (circuit_iff _ d).mp g cs

private theorem tightData (n : Nat) : Binary (tightCore n) ∧ (tightCore n).length=n+1 := by
  have pinsData (k : Nat) (l : k≤n) : Binary (pins n k l) ∧ (pins n k l).length=k := by
    induction k with
    | zero => exact ⟨fun _ m=>(nomatch m),rfl⟩
    | succ k ih =>
      obtain ⟨b,h⟩ := ih (Nat.le_of_lt l)
      rw [pins]
      refine ⟨?_,congrArg Nat.succ h⟩
      intro a m
      cases m with
      | head => rfl
      | tail _ q => exact b _ q
  obtain ⟨b,h⟩ := pinsData n (Nat.le_refl n)
  refine ⟨?_,congrArg Nat.succ h⟩
  unfold tightCore deny
  intro a m
  cases m with
  | head =>
    generalize e : pins n n (Nat.le_refl n)=xs at b ⊢
    cases xs with
    | nil => rfl
    | cons a xs => exact b a (.head _)
  | tail _ q => exact b _ q

/-- Deletion-minimality alone can overpay by the entire dimension. -/
theorem maximal_gap (n : Nat) :
    Binary (clash n::tightCore n) ∧ (tightCore n).Sublist (clash n::tightCore n) ∧
    Circuit (tightCore n) ∧ (tightCore n).length=n+1 ∧
    ∀ k,MaskBudget (clash n::tightCore n) k ↔ 1≤k := by
  obtain ⟨b,l⟩ := tightData n
  have d : Binary (clash n::tightCore n) := by
    intro a m
    cases m with
    | head => rfl
    | tail _ h => exact b _ h
  obtain ⟨rs,s,_,bad⟩ := (sharp_core n (n+1)).mpr (Nat.le_refl _)
  have no : ∀ f,¬Fits (tightCore n) f := fun f g=>bad f (fun a m=>g a (s.subset m))
  refine ⟨d,.cons _ (List.Sublist.refl _),optimal_core (List.Sublist.refl _) b no ?_,l,?_⟩
  · intro k u
    rw [l]
    exact (sharp_core n k).mp u
  intro k
  refine ⟨?_,fun hk=>(support_exact _ d _).mp
    ⟨[clash n],.cons₂ _ (List.nil_sublist _),hk,check_sound _ (clash_binary n) _ (clash_check n)⟩⟩
  cases k with
  | zero => exact fun h=>False.elim (positive_support _ d h)
  | succ k => exact fun _=>Nat.succ_le_succ (Nat.zero_le _)

#print axioms picked_exact
#print axioms optimal_core
#print axioms Shortest.circuit
#print axioms maximal_gap
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once

