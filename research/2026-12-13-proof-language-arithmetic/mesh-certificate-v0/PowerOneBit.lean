import PowerSeam
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs xs ys : List (Claim n)} {i : Fin n} {f g : Row n}

def OnlyBit (ts rs : List (Claim n)) (i : Fin n) :=
  ∀ j,mask ts j=true → mask rs j=true → j=i

/-- Cost in original occurrences of forcing a Boolean coordinate. -/
def ForceCost (ts : List (Claim n)) (i : Fin n) (v : Bool) (k : Nat) :=
  ∃ xs : List (Claim n),xs.Sublist ts ∧ xs.length≤k ∧ ∀ z,Fits xs z → z i=v

private theorem up (p : xs.Sublist ts) (j : Fin n) (a : mask xs j=true) : mask ts j=true := by
  cases e : mask ts j with
  | true => rfl
  | false =>
    have h := (mask_ok xs j).mpr (fun t m=>(mask_ok ts j).mp e t (p.subset m))
    exact False.elim (Bool.false_ne_true (h.symm.trans a))

private theorem binary_ne (a b c : Bool) (h : a≠c) (t : b≠c) : a=b := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

/-- The forced values can be read from *any* separate witnesses. They need
    not be independently unique before the contradiction is established. -/
theorem one_bit_budget (b : Binary ts) (d : Binary rs) (h : OnlyBit ts rs i)
    (u : Fits ts f) (v : Fits rs g) (k : Nat) :
    MaskBudget (ts++rs) k ↔ f i≠g i ∧
      ∃ a c,a+c≤k ∧ ForceCost ts i (f i) a ∧ ForceCost rs i (g i) c := by
  constructor
  · intro budget
    obtain ⟨xs,ys,p,q,l,no⟩ := (seam_budget b d k).mp budget
    have diff (z w) (r : Fits xs z) (s : Fits ys w) : z i≠w i := by
      intro e
      apply no z w r s
      intro j x y
      rw [h j (up p j x) (up q j y)]
      exact e
    have r : Fits xs f := fun t m=>u t (p.subset m)
    have s : Fits ys g := fun t m=>v t (q.subset m)
    have t := diff f g r s
    exact ⟨t,xs.length,ys.length,l,
      ⟨xs,p,Nat.le_refl _,fun z a=>binary_ne _ _ _ (diff z g a s) t⟩,
      ⟨ys,q,Nat.le_refl _,fun z a=>binary_ne _ _ _ (Ne.symm (diff f z r a)) (Ne.symm t)⟩⟩
  rintro ⟨t,a,c,l,⟨xs,p,lp,x⟩,⟨ys,q,lq,y⟩⟩
  refine (seam_budget b d k).mpr ⟨xs,ys,p,q,Nat.le_trans (Nat.add_le_add lp lq) l,?_⟩
  intro z w r s m
  obtain ⟨o,e⟩ := (seam_fit xs ys).mpr ⟨z,w,r,s,m⟩
  exact t ((x o (fun j u=>e j ((cat ..).mpr (.inl u)))).symm.trans
    (y o (fun j u=>e j ((cat ..).mpr (.inr u)))))

theorem one_bit_price (b : Binary ts) (d : Binary rs) (h : OnlyBit ts rs i)
    (u : Fits ts f) (v : Fits rs g) (a c : Nat)
    (left : ∀ j,ForceCost ts i (f i) j ↔ a≤j)
    (right : ∀ j,ForceCost rs i (g i) j ↔ c≤j) (k : Nat) :
    MaskBudget (ts++rs) k ↔ f i≠g i ∧ a+c≤k := by
  apply (one_bit_budget b d h u v k).trans
  constructor
  · rintro ⟨t,j,m,l,x,y⟩
    exact ⟨t,Nat.le_trans (Nat.add_le_add ((left j).mp x) ((right m).mp y)) l⟩
  exact fun ⟨t,l⟩=>⟨t,a,c,l,(left a).mpr (Nat.le_refl _),(right c).mpr (Nat.le_refl _)⟩

/-- Any contradictory joint system over this separator forces two nonempty
    local proofs and a joint support of at most dimension plus one. -/
theorem one_bit_bound (b : Binary ts) (d : Binary rs) (h : OnlyBit ts rs i)
    (u : Fits ts f) (v : Fits rs g) (bad : ∀ z,¬Fits (ts++rs) z) :
    f i≠g i ∧ ∃ a c,0<a ∧ 0<c ∧ a+c≤n+1 ∧ ForceCost ts i (f i) a ∧ ForceCost rs i (g i) c := by
  have w : Binary (ts++rs) := fun t m=>((cat ..).mp m).elim (b t) (d t)
  obtain ⟨t,a,c,l,x,y⟩ := (one_bit_budget b d h u v _).mp ((bounded_mask _ w).mp bad)
  have pos {us : List (Claim n)} {j : Nat} {z : Bool} (cost : ForceCost us i z j) : 0<j := by
    obtain ⟨vs,_,e,r⟩ := cost
    cases vs with
    | nil =>
      have p : false=z := r (fun _=>false) (fun _ m=>nomatch m)
      have q : true=z := r (fun _=>true) (fun _ m=>nomatch m)
      exact False.elim (Bool.false_ne_true (p.trans q.symm))
    | cons a xs => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le xs.length)) e
  exact ⟨t,a,c,pos x,pos y,l,x,y⟩

#print axioms one_bit_budget
#print axioms one_bit_price
#print axioms one_bit_bound
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once

