import PowerEntails
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat}

inductive Receipt where
  | counter (values : List Bool)
  | direct (selector : List Bool)
  | conflict (selector : List Bool)
deriving Repr

def decode (n : Nat) (xs : List Bool) : Row n := fun i=>getBit i.val n xs

def Meaning (n : Nat) (rs : List Line) (a : Line) : Receipt → Prop
  | .counter xs => xs.length=n ∧ (∀ r,r∈rs → Satisfied r (decode n xs)) ∧ ¬Satisfied a (decode n xs)
  | .direct bs => bs.length=rs.length ∧ sumMask n rs bs=a
  | .conflict bs => bs.length=rs.length ∧ sumMask n rs bs=⟨List.replicate n false,true⟩

def ValidReceipt (n : Nat) (rs : List Line) (a : Line) (p : Receipt) :=
  Wide n rs ∧ a.bits.length=n ∧ Meaning n rs a p

private def testAll (p : Line → Prop) [d : ∀ r,Decidable (p r)] : List Line → Bool
  | [] => true
  | r::rs => decide (p r) && testAll p rs

private theorem bothTrue (x y : Bool) : (x && y)=true ↔ x=true ∧ y=true := by
  cases x <;> cases y <;> constructor <;> intro h <;>
    first | exact ⟨rfl,rfl⟩ | rfl | contradiction | cases h; contradiction

private theorem good (p : Line → Prop) [d : ∀ r,Decidable (p r)] (rs : List Line) :
    testAll p rs=true ↔ ∀ r,r∈rs → p r := by
  induction rs with
  | nil => exact ⟨fun _ _ h=>(nomatch h),fun _=>rfl⟩
  | cons r rs ih =>
    rw [testAll]
    apply (bothTrue ..).trans
    constructor
    · intro h t m
      cases m with
      | head => exact of_decide_eq_true h.1
      | tail _ l => exact ih.mp h.2 _ l
    exact fun h=>⟨decide_eq_true (h r (.head _)),ih.mpr (fun t l=>h t (.tail _ l))⟩

private instance sat (a : Line) (f : Row n) : Decidable (Satisfied a f) :=
  inferInstanceAs (Decidable (dot f n (Nat.le_refl _) a.bits=a.rhs))

def sameLine (x y : Line) := decide (x.bits=y.bits) && decide (x.rhs=y.rhs)
private theorem sameLine_ok (x y : Line) : sameLine x y=true ↔ x=y := by
  apply (bothTrue ..).trans
  constructor
  · cases x;cases y
    intro h
    have l := of_decide_eq_true h.1
    have r := of_decide_eq_true h.2
    dsimp only at l r
    rw [l,r]
  intro h
  cases h
  exact ⟨decide_eq_true rfl,decide_eq_true rfl⟩

def verify (n : Nat) (rs : List Line) (a : Line) (p : Receipt) : Bool :=
  testAll (fun r=>r.bits.length=n) rs && (decide (a.bits.length=n) &&
    match p with
    | .counter xs => decide (xs.length=n) &&
        (testAll (fun r=>Satisfied r (decode n xs)) rs && decide (¬Satisfied a (decode n xs)))
    | .direct bs => decide (bs.length=rs.length) && sameLine (sumMask n rs bs) a
    | .conflict bs => decide (bs.length=rs.length) &&
        sameLine (sumMask n rs bs) ⟨List.replicate n false,true⟩)

private theorem viaAnd {x y : Bool} {P Q : Prop} (a : x=true ↔ P) (b : y=true ↔ Q) :
    (x && y)=true ↔ P ∧ Q :=
  (bothTrue ..).trans ⟨fun h=>⟨a.mp h.1,b.mp h.2⟩,fun h=>⟨a.mpr h.1,b.mpr h.2⟩⟩

private theorem dec (p : Prop) [Decidable p] : decide p=true ↔ p :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem verify_ok (n : Nat) (rs : List Line) (a : Line) (p : Receipt) :
    verify n rs a p=true ↔ ValidReceipt n rs a p := by
  unfold verify ValidReceipt Wide
  refine viaAnd (good ..) (viaAnd (dec _) ?_)
  cases p with
  | counter xs => exact viaAnd (dec _) (viaAnd (good ..) (dec _))
  | direct bs => exact viaAnd (dec _) (sameLine_ok ..)
  | conflict bs => exact viaAnd (dec _) (sameLine_ok ..)

#print axioms verify_ok

private theorem mlen (ts : List (Claim n)) : (ts.map pack).length=ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ h => exact congrArg Nat.succ h

private theorem contra (rs : List Line) (a : Line) (bs : List Bool) :
    Meaning n rs a (.conflict bs) ↔ checkMask n rs bs=true := by
  constructor
  · intro h
    unfold checkMask
    rw [h.2,h.1,decide_eq_true rfl]
    dsimp only
    rw [decide_eq_true rfl]
    rfl
  intro h
  obtain ⟨l,r⟩ := (bothTrue ..).mp h
  obtain ⟨k,y⟩ := (bothTrue ..).mp l
  exact ⟨of_decide_eq_true k,(sameLine_ok ..).mp ((bothTrue ..).mpr ⟨r,decide_eq_true y⟩)⟩

def restore (ts : List (Claim n)) (a : Claim n) (bin : Binary ts) (d : a.row.d=2)
    (p : Receipt) (h : verify n (ts.map pack) (pack a) p=true) : Evidence ts a :=
  have m := ((verify_ok ..).mp h).2.2
  match p with
  | .counter xs => .counter (decode n xs) ((solution ts bin _).mp m.2.1)
      (fun u=>m.2.2 ((pack_ok a d _).mpr u))
  | .direct bs => .direct bs ⟨m.1.trans (mlen ts),m.2⟩
  | .conflict bs => .conflict bs ((contra ..).mp m)

def erase {ts : List (Claim n)} {a : Claim n} : Evidence ts a → Receipt
  | .counter f _ _ => .counter (tab f n (Nat.le_refl _))
  | .direct bs _ => .direct bs
  | .conflict bs _ => .conflict bs

private theorem decode_ok (f : Row n) (r : Line) :
    Satisfied r (decode n (tab f n (Nat.le_refl _))) ↔ Satisfied r f := by
  have bit (i : Fin n) (k) (l : k≤n) (lt : i.val<k) : getBit i.val k (tab f k l)=f i := by
    induction k with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ k ih =>
      rw [tab,getBit]
      split
      next e => rw [show (⟨k,l⟩ : Fin n)=i from Fin.ext e.symm]
      next e => exact ih _ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e)
  have q (k) (l : k≤n) (xs) :
      dot (decode n (tab f n (Nat.le_refl _))) k l xs=dot f k l xs := by
    induction k generalizing xs with
    | zero => rfl
    | succ k ih =>
      cases xs with
      | nil => rfl
      | cons b xs =>
        rw [dot,dot,ih,show decode n (tab f n (Nat.le_refl _)) ⟨k,l⟩=f ⟨k,l⟩ from bit _ n _ l]
  exact ⟨fun h=>(q ..).symm.trans h,fun h=>(q ..).trans h⟩

theorem accepts (ts : List (Claim n)) (a : Claim n) (bin : Binary ts) (d : a.row.d=2)
    (p : Evidence ts a) : verify n (ts.map pack) (pack a) (erase p)=true := by
  refine (verify_ok ..).mpr ⟨wide ts,line_size a,?_⟩
  cases p with
  | direct bs h => exact ⟨h.1.trans (mlen ts).symm,h.2⟩
  | conflict bs h => exact (contra ..).mpr h
  | counter f g h =>
    have l (k) (x : k≤n) : (tab f k x).length=k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [tab,List.length_cons,ih]
    exact ⟨l ..,fun r m=>(decode_ok f r).mpr ((solution ts bin f).mpr g r m),
      fun bad=>h ((pack_ok a d f).mp ((decode_ok f _).mp bad))⟩

theorem inspect_passes (ts : List (Claim n)) (a : Claim n) (bin : Binary ts) (d : a.row.d=2) :
    verify n (ts.map pack) (pack a) (erase (inspect ts a bin d))=true :=
  accepts ts a bin d _

#print axioms restore
#print axioms accepts
#print axioms inspect_passes

/-- Eliminate a previously derived row from a second selector, using only the
    original selector masks and no additional decision procedure. -/
def inlineProof (bs : List Bool) : List Bool → List Bool
  | [] => []
  | false::cs => cs
  | true::cs => xorList bs cs

theorem substitute (ts : List (Claim n)) (a b : Claim n) (bs cs : List Bool)
    (p : ProofOf ts a bs) (q : ProofOf (a::ts) b cs) :
    ProofOf ts b (inlineProof bs cs) := by
  obtain ⟨k,h⟩ := q
  cases cs with
  | nil => contradiction
  | cons c cs =>
    have l := Nat.succ.inj (show cs.length+1=ts.length+1 from k)
    cases c with
    | false => exact ⟨l,h⟩
    | true =>
      obtain ⟨v,w⟩ := linear _ (wide ts) bs cs (p.1.trans (mlen ts).symm) (l.trans (mlen ts).symm)
      rw [p.2] at w
      exact ⟨v.trans (mlen ts),w.trans h⟩

#print axioms verify
#print axioms substitute

#eval [Receipt.direct [true,true], .direct [true], .direct [false,true],
       .counter [true,true,true], .conflict [true,true]].map
       (verify 3 ([ab,bc].map pack) (pack (opposite ac)))
#eval [Receipt.counter [false,false,false], .counter [], .counter [false,false,true]].map
       (verify 3 ([ab,bc].map pack) (pack ac))
#eval verify 3 ([ab,bc,ac].map pack) (pack ac) (.conflict [true,true,true])
#eval verify 3 [⟨[],false⟩] (pack ac) (.counter [false,false,false])
#eval inlineProof [true,true] [true,false,true]
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
