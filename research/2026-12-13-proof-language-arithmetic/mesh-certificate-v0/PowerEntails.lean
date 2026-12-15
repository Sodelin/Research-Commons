import PowerOnce
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat}

def opposite (a : Claim n) : Claim n := {a with right:=a.right+1}
def Entails (ts : List (Claim n)) (a : Claim n) := ∀ f,Fits ts f → Holds a f

theorem opposite_pack (a : Claim n) :
    pack (opposite a)=⟨(pack a).bits,!(pack a).rhs⟩ := by
  unfold pack opposite
  dsimp only
  rw [add_bit]
  change Line.mk _ (Bool.xor (parity a.left) (Bool.xor (parity a.right) true))=_
  cases parity a.left <;> cases parity a.right <;> rfl

theorem opposite_ok (a : Claim n) (d : a.row.d=2) (f : Row n) :
    Holds (opposite a) f ↔ ¬Holds a f := by
  apply (pack_ok (opposite a) d f).symm.trans
  rw [opposite_pack]
  have q := pack_ok a d f
  apply Iff.trans _ (show (¬Satisfied (pack a) f) ↔ ¬Holds a f from
    ⟨fun x y=>x (q.mpr y),fun x y=>x (q.mp y)⟩)
  unfold Satisfied
  dsimp only
  cases dot f n (Nat.le_refl _) (pack a).bits <;> cases (pack a).rhs <;>
    first | exact ⟨fun _ h=>by contradiction,fun _=>rfl⟩ | exact ⟨fun h=>by contradiction,fun h=>False.elim (h rfl)⟩

theorem augmented (ts : List (Claim n)) (a : Claim n) (d : a.row.d=2) :
    Entails ts a ↔ ∀ f,¬Fits (opposite a::ts) f := by
  constructor
  · exact fun e f t=>(opposite_ok a d f).mp (t _ (.head _)) (e f (fun b m=>t b (.tail _ m)))
  intro bad f h
  by_cases r : answer a f=true
  · exact (answer_ok ..).mp r
  apply False.elim
  apply bad f
  intro b m
  cases m with
  | head => exact (opposite_ok a d f).mpr (fun t=>r ((answer_ok ..).mpr t))
  | tail _ g => exact h b g

private theorem mix (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem zeros (k : Nat) : (List.replicate k false).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.length_cons,ih]

private theorem combine_dot (f : Row n) (k) (h : k≤n) (a b : List Bool)
    (x : a.length=k) (y : b.length=k) :
    (xorList a b).length=k ∧ dot f k h (xorList a b)=Bool.xor (dot f k h a) (dot f k h b) := by
  induction k generalizing a b with
  | zero => cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction
  | succ k ih =>
    cases a with
    | nil => contradiction
    | cons a xs =>
      cases b with
      | nil => contradiction
      | cons b ys =>
        obtain ⟨l,r⟩ := ih (Nat.le_of_lt h) xs ys (Nat.succ.inj x) (Nat.succ.inj y)
        rw [xorList,List.length_cons,l,dot,dot,dot,r,mix (dot ..) (f _ && _) (dot ..) (f _ && _)]
        cases f ⟨k,h⟩ <;> exact ⟨rfl,rfl⟩


private theorem size (rs : List Line) (w : Wide n rs) (bs : List Bool) :
    (sumMask n rs bs).bits.length=n := by
  induction rs generalizing bs with
  | nil => exact zeros _
  | cons r rs ih =>
    cases bs with
    | nil => exact zeros _
    | cons b bs =>
      have q := ih (fun a h=>w a (.tail _ h)) bs
      rw [sumMask]
      split
      · exact (combine_dot (fun _ : Fin n=>false) n (Nat.le_refl _) _ _ (w r (.head _)) q).1
      exact q



private theorem cancels (x y : List Bool) (l : x.length=n) (r : y.length=n)
    (z : xorList x y=List.replicate n false) : y=x := by
  induction n generalizing x y with
  | zero => cases x <;> cases y <;> first | rfl | contradiction
  | succ k ih =>
    cases x with
    | nil => contradiction
    | cons b xs =>
      cases y with
      | nil => contradiction
      | cons c ys =>
        rw [xorList,List.replicate_succ] at z
        obtain ⟨u,v⟩ := List.cons.inj z
        rw [ih xs ys (Nat.succ.inj l) (Nat.succ.inj r) v]
        cases b <;> cases c <;> first | rfl | contradiction

def ProofOf (ts : List (Claim n)) (a : Claim n) (bs : List Bool) :=
  bs.length=ts.length ∧ sumMask n (ts.map pack) bs=pack a

private theorem len (ts : List (Claim n)) : (ts.map pack).length=ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ h => exact congrArg Nat.succ h

private theorem andOk (x y : Bool) (e : (x && y)=true) : x=true ∧ y=true := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem peel (ts : List (Claim n)) (a : Claim n) (bs : List Bool)
    (ok : checkMask n ((opposite a::ts).map pack) (true::bs)=true) : ProofOf ts a bs := by
  rw [List.map_cons,opposite_pack] at ok
  unfold checkMask at ok
  obtain ⟨g,z⟩ := andOk _ _ ok
  obtain ⟨k,r⟩ := andOk _ _ g
  have l := Nat.succ.inj (show bs.length+1=(ts.map pack).length+1 from of_decide_eq_true k)
  refine ⟨l.trans (len ts),?_⟩
  have v : xorList (pack a).bits (sumMask n (ts.map pack) bs).bits=List.replicate n false :=
    of_decide_eq_true z
  have b := cancels _ _ (line_size a) (size _ (wide ts) bs) v
  change Bool.xor (!(pack a).rhs) (sumMask n (ts.map pack) bs).rhs=true at r
  generalize sumMask n (ts.map pack) bs=u at b r ⊢
  generalize pack a=t at b r ⊢
  cases u with
  | mk xs x =>
    cases t with
    | mk ys y =>
      change xs=ys at b
      rw [b]
      cases x <;> cases y <;> first | rfl | contradiction
#print axioms augmented
#print axioms peel

theorem proof_sound (ts : List (Claim n)) (a : Claim n) (bin : Binary ts)
    (d : a.row.d=2) (bs : List Bool) (ok : ProofOf ts a bs) : Entails ts a := by
  apply (augmented ts a d).mpr
  have b : Binary (opposite a::ts) := by
    intro r m
    cases m with
    | head => exact d
    | tail _ l => exact bin r l
  apply check_sound _ b (true::bs)
  unfold checkMask
  rw [List.map_cons,opposite_pack,List.length_cons,List.length_cons,ok.1,len]
  have z (ys : List Bool) : xorList ys ys=List.replicate ys.length false := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.length_cons,List.replicate_succ,xorList,ih]
      cases y <;> rfl
  have x := z (pack a).bits
  rw [line_size] at x
  have y : Bool.xor (!(pack a).rhs) (pack a).rhs=true := by cases (pack a).rhs <;> rfl
  rw [sumMask,if_pos rfl,ok.2]
  dsimp only [plus]
  rw [x,y,decide_eq_true rfl,decide_eq_true rfl]
  rfl

/-- A direct proof does not assert the premises are consistent. -/
inductive Evidence (ts : List (Claim n)) (a : Claim n) where
  | counter (f : Row n) (valid : Fits ts f) (reject : ¬Holds a f)
  | direct (bs : List Bool) (proof : ProofOf ts a bs)
  | conflict (bs : List Bool) (proof : checkMask n (ts.map pack) bs=true)

def unpack (ts : List (Claim n)) (a : Claim n) :
    (bs : List Bool) → checkMask n ((opposite a::ts).map pack) bs=true → Evidence ts a
  | [],ok => False.elim (by have l := mask_length _ _ ok;contradiction)
  | true::bs,ok => .direct bs (peel ts a bs ok)
  | false::bs,ok => .conflict bs (by
      have l := Nat.succ.inj (show bs.length+1=(ts.map pack).length+1 from mask_length _ _ ok)
      unfold checkMask at *
      rw [List.map_cons,List.length_cons,List.length_cons,l,decide_eq_true rfl,sumMask,if_neg Bool.false_ne_true] at ok
      rw [l,decide_eq_true rfl]
      exact ok)

def inspect (ts : List (Claim n)) (a : Claim n) (bin : Binary ts) (d : a.row.d=2) :
    Evidence ts a :=
  have b : Binary (opposite a::ts) := by
    intro r m
    cases m with
    | head => exact d
    | tail _ l => exact bin r l
  match e : decideSource (opposite a::ts) b with
  | .inl f =>
    have u := (branches _ b).1 f e
    .counter f (fun r m=>u r (.tail _ m)) ((opposite_ok a d f).mp (u _ (.head _)))
  | .inr mask => unpack ts a mask.val mask.property

theorem consequence (ts : List (Claim n)) (a : Claim n) (bin : Binary ts) (d : a.row.d=2) :
    Entails ts a ↔ (∃ bs,ProofOf ts a bs) ∨ (∃ bs,checkMask n (ts.map pack) bs=true) := by
  constructor
  · intro h
    cases inspect ts a bin d with
    | counter f valid reject => exact False.elim (reject (h f valid))
    | direct bs ok => exact Or.inl ⟨bs,ok⟩
    | conflict bs ok => exact Or.inr ⟨bs,ok⟩
  rintro (⟨bs,t⟩|⟨bs,t⟩)
  · exact proof_sound ts a bin d bs t
  exact fun f h=>False.elim (check_sound ts bin bs t f h)

theorem span_exact (ts : List (Claim n)) (a : Claim n) (bin : Binary ts) (d : a.row.d=2)
    (z : Row n) (ok : Fits ts z) : Entails ts a ↔ ∃ bs,ProofOf ts a bs := by
  apply (consequence ts a bin d).trans
  constructor
  · rintro (h|⟨bs,t⟩)
    · exact h
    exact False.elim (check_sound ts bin bs t z ok)
  exact Or.inl
#print axioms proof_sound
#print axioms unpack
#print axioms inspect
#print axioms consequence
#print axioms span_exact

def view (ts : List (Claim n)) (a : Claim n) (bin : Binary ts) (d : a.row.d=2) :=
  match inspect ts a bin d with
  | .direct bs _ => ("derived",bs)
  | .counter f _ _ => ("counter",tab f n (Nat.le_refl _))
  | .conflict bs _ => ("conflict",bs)
private theorem cycleBinary : Binary [ab,bc,ac] := by
  intro t h
  cases h with
  | head => rfl
  | tail _ h =>
    cases h with
    | head => rfl
    | tail _ h =>
      cases h with
      | head => rfl
      | tail _ h => contradiction


private theorem chain : Binary [ab,bc] := by
  intro t m
  cases m with
  | head => rfl
  | tail _ h =>
    cases h with
    | head => rfl
    | tail _ h => contradiction
#eval [view [ab,bc] (opposite ac) chain rfl,view [ab,bc] ac chain rfl,
       view [ab,bc,ac] (pair .blank .blank 1) cycleBinary rfl]
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
