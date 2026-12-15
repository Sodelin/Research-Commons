import PowerSupport
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs : List (Claim n)}

def Circuit (ts : List (Claim n)) :=
  (∀ f,¬Fits ts f) ∧ ∀ rs : List (Claim n),rs.Sublist ts → rs.length<ts.length → ∃ f,Fits rs f

def UniqueFull (ts : List (Claim n)) :=
  ∀ bs,checkMask n (ts.map pack) bs=true ↔ bs=List.replicate ts.length true

private theorem full (xs : List Bool) : weight xs<xs.length ∨ xs=List.replicate xs.length true := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    cases x with
    | false =>
      apply Or.inl
      cases ih with
      | inl p => exact Nat.lt_succ_of_lt p
      | inr p =>
        have h (k) : weight (List.replicate k true)=k := by
          induction k with
          | zero => rfl
          | succ k t => rw [List.replicate_succ,weight,t]
        rw [weight,List.length_cons,show weight xs=xs.length from (congrArg weight p).trans (h _)]
        exact Nat.lt_succ_self _
    | true =>
      cases ih with
      | inl p => exact Or.inl (Nat.succ_lt_succ p)
      | inr p =>
        rw [List.length_cons,List.replicate_succ]
        exact Or.inr (congrArg (List.cons true) p)

private theorem binSub (p : rs.Sublist ts) (b : Binary ts) : Binary rs := by
  induction p with
  | slnil => exact b
  | cons _ _ ih => exact ih (fun x h=>b x (.tail _ h))
  | cons₂ _ _ ih =>
    intro x m
    cases m with
    | head => exact b _ (.head _)
    | tail _ h => exact ih (fun y k=>b y (.tail _ k)) x h

theorem circuit_iff (ts : List (Claim n)) (b : Binary ts) : Circuit ts ↔ UniqueFull ts := by
  constructor
  · intro c
    have unique (bs : List Bool) (h : checkMask n (ts.map pack) bs=true) :
        bs=List.replicate ts.length true := by
      have l := (clash_derived bs h).1
      cases full bs with
      | inr p => rw [p,l]
      | inl p =>
        rw [l] at p
        obtain ⟨rs,s,q,t⟩ := (support_exact ts b (weight bs)).mpr ⟨bs,h,Nat.le_refl _⟩
        obtain ⟨f,g⟩ := c.2 rs s (Nat.lt_of_le_of_lt q p)
        exact False.elim (t f g)
    intro bs
    refine ⟨unique bs,?_⟩
    intro e
    obtain ⟨cs,h⟩ := (iff_mask ts b).mp c.1
    rw [e,←unique cs h]
    exact h
  intro h
  refine ⟨check_sound ts b _ ((h _).mpr rfl),?_⟩
  intro rs s l
  have d := binSub s b
  cases e : decideSource rs d with
  | inl f => exact ⟨f,(branches rs d).1 _ e⟩
  | inr bs =>
    obtain ⟨cs,v,q⟩ := (support_exact ts b rs.length).mp
      ⟨rs,s,Nat.le_refl _,check_sound _ d _ bs.property⟩
    have g (k) : weight (List.replicate k true)=k := by
      induction k with
      | zero => rfl
      | succ k t => rw [List.replicate_succ,weight,t]
    rw [(h cs).mp v,g] at q
    exact False.elim (Nat.not_le_of_lt l q)
#print axioms circuit_iff

def Separates (ts : List (Claim n)) :=
  ∀ (xs : List (Claim n)) a ys,ts=xs++(a::ys) → ∃ f,Fits (xs++ys) f ∧ ¬Holds a f

private theorem minusOne (xs : List (Claim n)) a ys :
    (xs++ys).Sublist (xs++(a::ys)) ∧ (xs++ys).length<(xs++(a::ys)).length := by
  induction xs with
  | nil => exact ⟨.cons a (List.Sublist.refl _),Nat.lt_succ_self _⟩
  | cons x xs ih => exact ⟨.cons₂ x ih.1,Nat.succ_lt_succ ih.2⟩

theorem Circuit.witness (c : Circuit ts) : Separates ts := by
  intro xs a ys e
  subst ts
  obtain ⟨p,l⟩ := minusOne xs a ys
  obtain ⟨f,u⟩ := c.2 _ p l
  refine ⟨f,u,?_⟩
  intro no
  apply c.1 f
  intro x m
  cases (cat ..).mp m with
  | inl g => exact u _ ((cat ..).mpr (.inl g))
  | inr g =>
    cases g with
    | head => exact no
    | tail _ h => exact u _ ((cat ..).mpr (.inr h))

private theorem traceFrom (s : Separates ts) (p : rs.Sublist ts) : Nonempty (Trace rs rs) := by
  induction p with
  | slnil => exact ⟨.start⟩
  | cons a _ ih =>
    apply ih
    intro xs u ys e
    obtain ⟨f,g,t⟩ := s (a::xs) u ys (congrArg (List.cons a) e)
    exact ⟨f,fun _ m=>g _ (.tail _ m),t⟩
  | @cons₂ us vs a p ih =>
    have z : Separates vs := by
      intro xs u ys e
      obtain ⟨f,g,t⟩ := s (a::xs) u ys (congrArg (List.cons a) e)
      exact ⟨f,fun _ m=>g _ (.tail _ m),t⟩
    obtain ⟨t⟩ := ih z
    obtain ⟨f,g,h⟩ := s [] a vs rfl
    have sub {us vs : List (Claim n)} (v : us.Sublist vs) : ∀ x,x∈us → x∈vs := by
      induction v with
      | slnil => exact fun _ m=>m
      | cons a _ ih => exact fun x m=>.tail _ (ih _ m)
      | cons₂ a _ ih =>
        intro x m
        cases m with
        | head => exact .head _
        | tail _ l => exact .tail _ (ih _ l)
    exact ⟨.keep t f (fun x m=>g _ (sub p x m)) h⟩

theorem Circuit.proper (c : Circuit ts) (b : Binary ts)
    (p : rs.Sublist ts) (l : rs.length<ts.length) : Independent rs := by
  obtain ⟨f,g⟩ := c.2 rs p l
  obtain ⟨t⟩ := traceFrom c.witness p
  exact t.independent (binSub p b) f g
#print axioms Circuit.witness
#print axioms Circuit.proper

private theorem missing (p : rs.Sublist ts) (l : rs.length<ts.length) :
    ∃ xs a ys,ts=xs++(a::ys) ∧ rs.Sublist (xs++ys) := by
  induction p with
  | slnil => exact False.elim (Nat.lt_irrefl _ l)
  | @cons us vs a p _ => exact ⟨[],a,vs,rfl,p⟩
  | cons₂ a _ ih =>
    obtain ⟨xs,x,ys,e,q⟩ := ih (Nat.lt_of_succ_lt_succ l)
    exact ⟨a::xs,x,ys,congrArg (List.cons a) e,.cons₂ a q⟩

theorem circuit_deletions (ts : List (Claim n)) :
    Circuit ts ↔ (∀ f,¬Fits ts f) ∧ Separates ts := by
  refine ⟨fun c=>⟨c.1,c.witness⟩,?_⟩
  rintro ⟨h,s⟩
  refine ⟨h,?_⟩
  intro rs p l
  obtain ⟨xs,a,ys,e,q⟩ := missing p l
  obtain ⟨f,g,_⟩ := s xs a ys e
  refine ⟨f,?_⟩
  have sub {us vs : List (Claim n)} (v : us.Sublist vs) : Fits vs f → Fits us f := by
    induction v with
    | slnil => exact id
    | cons _ _ ih => exact fun u=>ih (fun _ m=>u _ (.tail _ m))
    | cons₂ _ _ ih =>
      intro u x m
      cases m with
      | head => exact u _ (.head _)
      | tail _ y => exact ih (fun _ m=>u _ (.tail _ m)) x y
  exact sub q g

/-- Every deletion forces precisely the opposite answer for the missing row;
    this consequence has exactly one positional selector over the survivors. -/
theorem Circuit.opposite_unique (c : Circuit ts) (b : Binary ts)
    (xs : List (Claim n)) a ys (e : ts=xs++(a::ys)) :
    ∃ bs,ProofOf (xs++ys) (opposite a) bs ∧
      ∀ cs,ProofOf (xs++ys) (opposite a) cs → cs=bs := by
  subst ts
  obtain ⟨p,l⟩ := minusOne xs a ys
  obtain ⟨z,g⟩ := c.2 _ p l
  have d := b a ((cat ..).mpr (.inr (.head _)))
  have u : Entails (xs++ys) (opposite a) := by
    intro f v
    apply (opposite_ok _ d f).mpr
    intro h
    apply c.1 f
    intro x m
    cases (cat ..).mp m with
    | inl j => exact v _ ((cat ..).mpr (.inl j))
    | inr j =>
      cases j with
      | head => exact h
      | tail _ r => exact v _ ((cat ..).mpr (.inr r))
  obtain ⟨bs,y⟩ := (span_exact _ _ (binSub p b) (show (opposite a).row.d=2 from d) z g).mp u
  exact ⟨bs,y,fun cs r=>(c.proper b p l).unique cs bs r.1 y.1 (congrArg Line.bits (r.2.trans y.2.symm))⟩
#print axioms circuit_deletions
#print axioms Circuit.opposite_unique

private theorem swap (a b c : Line) : plus b (plus a c)=plus a (plus b c) := by
  have sw (i j k : Bool) : Bool.xor j (Bool.xor i k)=Bool.xor i (Bool.xor j k) := by
    cases i <;> cases j <;> cases k <;> rfl
  have t (x y z : List Bool) : xorList y (xorList x z)=xorList x (xorList y z) := by
    induction x generalizing y z with
    | nil => cases y <;> rfl
    | cons x xs ih =>
      cases y with
      | nil => cases z <;> rfl
      | cons y ys =>
        cases z with
        | nil => rfl
        | cons z zs => rw [xorList,xorList,xorList,xorList,ih,sw]
  dsimp only [plus]
  rw [sw,t]

private def gatherAll (rs : List (Claim n)) :=
  sumMask n (rs.map pack) (List.replicate rs.length true)

private theorem front (a : Claim n) (rs : List (Claim n)) :
    gatherAll (a::rs)=plus (pack a) (gatherAll rs) := by
  unfold gatherAll
  rw [List.length_cons,List.replicate_succ]
  rfl

private theorem pull (xs : List (Claim n)) (a : Claim n) (ys : List (Claim n)) :
    gatherAll (xs++(a::ys))=plus (pack a) (gatherAll (xs++ys)) := by
  induction xs with
  | nil => exact front _ _
  | cons x xs ih =>
    rw [List.cons_append,List.cons_append,front,front x,ih,swap (pack a)]

theorem Circuit.opposite_full (c : Circuit ts) (b : Binary ts)
    (xs : List (Claim n)) a ys (e : ts=xs++(a::ys)) (bs : List Bool) :
    ProofOf (xs++ys) (opposite a) bs ↔ bs=List.replicate (xs++ys).length true := by
  obtain ⟨cs,p,h⟩ := c.opposite_unique b xs a ys e
  have t := clash_derived _ ((((circuit_iff ts b).mp c) _).mpr rfl)
  have g : gatherAll ts=pack (clash n) := t.2
  rw [e,pull,clash_row] at g
  have q : pack (opposite (opposite a))=pack a := by
    rw [opposite_pack,opposite_pack]
    dsimp only
    cases pack a with
    | mk xs b => cases b <;> rfl
  have r (k) : (List.replicate k true).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.length_cons,ih]
  have l (ts : List (Claim n)) : (ts.map pack).length=ts.length := by
    induction ts with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  have y : ProofOf (xs++ys) (opposite a) (List.replicate (xs++ys).length true) := by
    apply peel
    unfold checkMask
    rw [List.length_cons,l,List.length_cons,r,decide_eq_true rfl,List.map_cons,q,sumMask,if_pos rfl]
    unfold gatherAll at g
    rw [g]
    dsimp only
    rw [decide_eq_true rfl]
    rfl
  exact ⟨fun u=>(h bs u).trans (h _ y).symm,fun v=>v.symm ▸ y⟩
#print axioms Circuit.opposite_full

#eval [[true,true],[true,false],[false,true]].map
  (fun bs=>verify 3 ([ab,ac].map pack) (pack (opposite bc)) (.direct bs))
#eval [[],[true]].map
  (fun bs=>verify 0 [] (pack (opposite (clash 0))) (.direct bs))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
