import PowerBasis
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs : List (Claim n)} {α β : Type}

private def Distinct : List α → Prop
  | [] => True
  | a::xs => (a∉xs) ∧ Distinct xs

private theorem inject (f : α → β) (xs : List α) (d : Distinct xs)
    (h : ∀ x,x∈xs → ∀ y,y∈xs → f x=f y → x=y) : Distinct (xs.map f) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨?_,ih d.2 (fun a m b l=>h a (.tail _ m) b (.tail _ l))⟩
    intro e
    obtain ⟨y,u,v⟩ := (mapped ..).mp e
    exact d.1 ((h y (.tail _ u) x (.head _) v) ▸ u)

private theorem union (xs ys : List α) (d : Distinct xs) (e : Distinct ys)
    (h : ∀ a,a∈xs → a∉ys) : Distinct (xs++ys) := by
  induction xs with
  | nil => exact e
  | cons x xs ih =>
    exact ⟨fun g=>((cat ..).mp g).elim d.1 (h _ (.head _)),ih d.2 (fun a m=>h a (.tail _ m))⟩

private theorem cut (q : List α) (i : α) (e : i∈q) :
    ∃ r : List α,r.length+1=q.length ∧ ∀ j,j∈q → j≠i → j∈r := by
  induction q with
  | nil => nomatch e
  | cons a q ih =>
    cases e with
    | head =>
      refine ⟨q,rfl,?_⟩
      intro j l t
      cases l with
      | head => exact (t rfl).elim
      | tail _ h => exact h
    | tail _ m =>
      obtain ⟨r,p,t⟩ := ih m
      refine ⟨a::r,congrArg Nat.succ p,?_⟩
      intro j l v
      cases l with
      | head => exact .head _
      | tail _ h => exact .tail _ (t j h v)

private theorem compareLen (xs ys : List α) (d : Distinct xs) (h : ∀ x,x∈xs → x∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨r,v,u⟩ := cut ys a (h _ (.head _))
    rw [←v]
    apply Nat.succ_le_succ (ih r d.2 _)
    intro x m
    exact u _ (h _ (.tail _ m)) (fun g=>d.1 (g ▸ m))

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false::·) ++ (words k).map (true::·)

private theorem distinct (k) : Distinct (words k) := by
  induction k with
  | zero => exact ⟨fun e=>(nomatch e),True.intro⟩
  | succ k ih =>
    rw [words]
    refine union _ _ (inject _ _ ih (fun _ _ _ _ h=>(List.cons.inj h).2))
      (inject _ _ ih (fun _ _ _ _ h=>(List.cons.inj h).2)) ?_
    intro a x y
    obtain ⟨u,_,rfl⟩ := (mapped ..).mp x
    obtain ⟨v,_,e⟩ := (mapped ..).mp y
    exact Bool.false_ne_true (List.cons.inj e).1.symm

private theorem member (k) (bs : List Bool) : bs∈words k ↔ bs.length=k := by
  induction k generalizing bs with
  | zero =>
    constructor
    · intro e
      cases e with
      | head => rfl
      | tail _ m => contradiction
    intro l
    cases bs with
    | nil => exact .head _
    | cons _ _ => contradiction
  | succ k ih =>
    rw [words]
    apply (cat ..).trans
    constructor
    · rintro (h|h) <;> obtain ⟨cs,m,rfl⟩ := (mapped ..).mp h <;> exact congrArg Nat.succ ((ih cs).mp m)
    intro l
    cases bs with
    | nil => contradiction
    | cons b cs =>
      have e := (ih cs).mpr (Nat.succ.inj l)
      cases b with
      | false => exact Or.inl ((mapped ..).mpr ⟨cs,e,rfl⟩)
      | true => exact Or.inr ((mapped ..).mpr ⟨cs,e,rfl⟩)

private theorem mlen (xs : List α) (f : α→β) : (xs.map f).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ h => exact congrArg Nat.succ h

private theorem growth (k) : (words k).length<(words (k+1)).length := by
  have u (xs ys : List (List Bool)) : (xs++ys).length=xs.length+ys.length := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons _ _ ih => rw [List.cons_append,List.length_cons,List.length_cons,ih,Nat.succ_add]
  induction k with
  | zero => exact Nat.lt_succ_self _
  | succ k ih =>
    have w (i) : (words (i+1)).length=(words i).length+(words i).length := by rw [words,u,mlen,mlen]
    rw [w (k+1)]
    exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.zero_le _) ih) _

private theorem reflectSize (i j) (e : (words i).length≤(words j).length) : i≤j := by
  cases Nat.lt_or_ge j i with
  | inr h => exact h
  | inl h =>
    have g : (words j).length<(words i).length := by
      clear e
      induction h with
      | refl => exact growth _
      | step _ ih => exact Nat.lt_trans ih (growth _)
    exact False.elim (Nat.not_lt_of_ge e g)

private theorem sameSize (rs : List Line) (w : Wide n rs) (bs : List Bool) :
    (sumMask n rs bs).bits.length=n := by
  have z (k : Nat) : (List.replicate k false).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.length_cons,ih]
  have q (k) (xs ys : List Bool) (x : xs.length=k) (y : ys.length=k) :
      (xorList xs ys).length=k := by
    induction k generalizing xs ys with
    | zero => cases xs <;> cases ys <;> first | rfl | contradiction
    | succ k ih =>
      cases xs <;> cases ys <;> try contradiction
      exact congrArg Nat.succ (ih _ _ (Nat.succ.inj x) (Nat.succ.inj y))
  induction rs generalizing bs with
  | nil => exact z _
  | cons r rs ih =>
    cases bs with
    | nil => exact z _
    | cons b bs =>
      have t := ih (fun a h=>w a (.tail _ h)) bs
      cases b with
      | true => exact q _ _ _ (w r (.head _)) t
      | false => exact t

private theorem cancel (xs ys : List Bool) (l : xs.length=ys.length)
    (e : xorList xs ys=List.replicate xs.length false) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rw [xorList,List.length_cons,List.replicate_succ] at e
      obtain ⟨u,v⟩ := List.cons.inj e
      rw [ih _ (Nat.succ.inj l) v]
      cases a <;> cases b <;> first | rfl | contradiction

theorem Independent.unique (p : Independent rs) (bs cs : List Bool) (l : bs.length=rs.length)
    (m : cs.length=rs.length)
    (e : (sumMask n (rs.map pack) bs).bits=(sumMask n (rs.map pack) cs).bits) : bs=cs := by
  obtain ⟨a,b⟩ := linear _ (wide rs) bs cs (l.trans (mlen ..).symm) (m.trans (mlen ..).symm)
  apply cancel _ _ (l.trans m.symm)
  rw [l]
  apply p _ (a.trans (mlen ..))
  have u (xs : List Bool) : xorList xs xs=List.replicate xs.length false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [xorList,List.length_cons,List.replicate_succ,ih];cases x <;> rfl
  rw [b]
  dsimp only [plus]
  rw [e,u,sameSize _ (wide rs)]
#print axioms Independent.unique


theorem Independent.bound (p : Independent rs) : rs.length≤n := by
  let f := fun bs=> (sumMask n (rs.map pack) bs).bits
  have d := inject f (words rs.length) (distinct _) (fun x u y v=>
    p.unique x y ((member ..).mp u) ((member ..).mp v))
  apply reflectSize
  rw [←mlen (words rs.length) f]
  apply compareLen _ _ d
  intro x h
  obtain ⟨a,_,rfl⟩ := (mapped ..).mp h
  exact (member ..).mpr (sameSize _ (wide rs) a)

private theorem liftMask (us rs : List (Claim n)) (h : ∀ a,a∈rs → ∃ bs,ProofOf us a bs)
    (xs : List Bool) (l : xs.length=rs.length) :
    ∃ ys : List Bool,ys.length=us.length ∧ sumMask n (us.map pack) ys=sumMask n (rs.map pack) xs := by
  induction rs generalizing xs with
  | nil =>
    have z (q : List (Claim n)) :
        (List.replicate q.length false).length=q.length ∧
        sumMask n (q.map pack) (List.replicate q.length false)=blank n := by
      induction q with
      | nil => exact ⟨rfl,rfl⟩
      | cons a q ih =>
        rw [List.length_cons,List.replicate_succ]
        exact ⟨congrArg Nat.succ ih.1,ih.2⟩
    exact ⟨_,z us⟩
  | cons a rs ih =>
    cases xs with
    | nil => contradiction
    | cons b xs =>
      obtain ⟨ys,m,v⟩ := ih (fun t g=>h t (.tail _ g)) xs (Nat.succ.inj l)
      cases b with
      | false => exact ⟨ys,m,v⟩
      | true =>
        obtain ⟨bs,k,u⟩ := h a (.head _)
        obtain ⟨j,c⟩ := linear _ (wide us) bs ys (k.trans (mlen ..).symm) (m.trans (mlen ..).symm)
        rw [u,v] at c
        exact ⟨_,j.trans (mlen ..),c⟩

theorem Independent.price (p : Independent rs) (us : List (Claim n))
    (h : ∀ a,a∈rs → ∃ bs,ProofOf us a bs) : rs.length≤us.length := by
  let f := sumMask n (rs.map pack)
  let g := sumMask n (us.map pack)
  have d := inject f (words rs.length) (distinct _) (fun x u y v e=>
    p.unique x y ((member ..).mp u) ((member ..).mp v) (congrArg Line.bits e))
  apply reflectSize
  rw [←mlen (words rs.length) f,←mlen (words us.length) g]
  apply compareLen _ _ d
  intro x t
  obtain ⟨a,b,rfl⟩ := (mapped ..).mp t
  obtain ⟨y,l,r⟩ := liftMask us rs h a ((member ..).mp b)
  exact (mapped ..).mpr ⟨y,(member ..).mpr l,r⟩

/-- Even a different feasible binary affine presentation implying all the
    originals cannot have fewer rows. It need not be an original subroster. -/
theorem Trace.minimal (p : Trace ts rs) (bin : Binary ts) (us : List (Claim n))
    (b : Binary us) (z : Row n) (ok : Fits us z) (h : ∀ f,Fits us f → Fits ts f) :
    rs.length≤us.length := by
  apply (p.independent bin z (h z ok)).price
  intro a m
  exact (span_exact us a b (bin _ (p.subset a m)) z ok).mp (fun f g=>h f g a (p.subset a m))

theorem Trace.sameCount {us vs : List (Claim n)} (p : Trace ts rs) (q : Trace us vs)
    (bin : Binary ts) (b : Binary us) (z : Row n) (ok : Fits ts z) (h : ∀ f,Fits us f ↔ Fits ts f) :
    rs.length=vs.length :=
  Nat.le_antisymm
    (p.minimal bin vs (fun a m=>b a (q.subset a m)) z ((q.equiv b z).mp ((h z).mpr ok))
      (fun f g=>(h f).mp ((q.equiv b f).mpr g)))
    (q.minimal b rs (fun a m=>bin a (p.subset a m)) z ((p.equiv bin z).mp ok)
      (fun f g=>(h f).mpr ((p.equiv bin f).mpr g)))
#print axioms Independent.bound
#print axioms Independent.price
#print axioms Trace.minimal
#print axioms Trace.sameCount
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
