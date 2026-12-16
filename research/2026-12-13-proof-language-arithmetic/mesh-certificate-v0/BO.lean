namespace BlindB9T5.Open
inductive T where
| e
| X : Nat → T
| S : T → T
| P : T → T → T
deriving DecidableEq
open T
inductive J : T → T → Prop where
| r1 (x) : J (P x e) x
| r2 (x y) : J (P x (S y)) (S (P x y))
| r3 {x y} : J x y → J (S x) (S y)
| r4 {x y z} : J x y → J y z → J x z
| r5 (x) : J x x
| r6 {x y} : J x y → J y x
| r7 {x y u v} : J x u → J y v → J (P x y) (P u v)


def merge (a : T) : T → T
| e => a
| S b => S (merge a b)
| X i => P a (X i)
| P x y => P a (P x y)
def n : T → T
| e => e
| X i => X i
| S a => S (n a)
| P a b => merge (n a) (n b)
theorem certify (a b) : J (P a b) (merge a b) := by
  induction b with
  | e => exact .r1 _
  | X _ => exact .r5 _
  | S _ h => exact .r4 (.r2 _ _) (.r3 h)
  | P _ _ _ _ => exact .r5 _
theorem proofN (t) : J t (n t) := by
  induction t with
  | e | X _ => exact .r5 _
  | S _ h => exact .r3 h
  | P _ _ h k => exact .r4 (.r7 h k) (certify _ _)
theorem sound {a b} (p : J a b) : n a = n b := by
  induction p with
  | r1 | r2 | r5 => rfl
  | r3 _ h => exact congrArg S h
  | r4 _ _ h k => exact h.trans k
  | r6 _ h => exact h.symm
  | r7 _ _ h k => rw [n,n,h,k]
theorem classify (a b) : J a b ↔ n a = n b := by
  refine ⟨sound,fun h => .r4 (proofN a) (.r6 ?_)⟩
  rw [h]
  exact proofN _
def test (a b) : Decidable (J a b) := decidable_of_iff (n a = n b) (classify a b).symm
def free : T → Bool
| e => true
| X _ => false
| S a => free a
| P a b => free a && free b
def plain : T → Bool
| e => true
| S t => plain t
| _ => false
theorem fm (a b) : plain (merge a b) = (plain a && plain b) := by
  induction b with
  | e => simp [merge,plain]
  | X _ | P _ _ _ _ => simp [merge,plain]
  | S _ h => exact h
theorem fn (a) : plain (n a) = free a := by
  induction a with
  | e | X _ => rfl
  | S _ h => exact h
  | P _ _ h k => rw [n,fm,h,k]; rfl
def depth : T → Nat
| P _ b => depth b + 1
| _ => 0
theorem strict (a b : T) : b ≠ P a b := by
  intro h
  have k := congrArg depth h
  exact Nat.ne_of_lt (Nat.lt_succ_self (depth b)) k
theorem boundary (a b c) : (merge (merge a b) c = merge a (merge b c)) ↔ plain c = true := by
  induction c with
  | e => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | S _ h => simp only [merge,S.injEq,plain,h]
  | X i =>
    constructor
    · intro h; exact False.elim (strict b (X i) (P.inj h).2)
    · intro h; contradiction
  | P x y _ _ =>
    constructor
    · intro h; exact False.elim (strict b (P x y) (P.inj h).2)
    · intro h; contradiction
theorem assocBoundary (a b c) : J (P (P a b) c) (P a (P b c)) ↔ free c = true := by
  rw [classify,←fn c]
  exact boundary (n a) (n b) (n c)
#check classify
#print axioms classify
#check assocBoundary
#print axioms assocBoundary
end BlindB9T5.Open
