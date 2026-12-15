import PowerGauss
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed
variable {n : Nat}


private theorem odd (x : Nat) : 2 ∣ x+1 ↔ ¬(2 ∣ x) := by
  induction x with
  | zero =>
    have h : ¬(2 ∣ 1) := fun e=>Bool.false_ne_true ((check_ok 2 1).mpr e)
    exact ⟨fun t=>False.elim (h t),fun t=>False.elim (t ⟨0,rfl⟩)⟩
  | succ x ih =>
    have r : 2 ∣ x+2 ↔ 2 ∣ x :=
      (same_ok (d:=2) (by decide) (x+2) 0).symm.trans
        ((shift (d:=2) (a:=2) (b:=0) (by decide) ⟨0,by decide,1,0,rfl,rfl⟩ x 0).trans
          (same_ok (d:=2) (by decide) x 0))
    constructor
    · intro a b;exact ih.mp b (r.mp a)
    intro a
    by_cases h : check 2 x=true
    · exact r.mpr ((check_ok ..).mp h)
    exact False.elim (a (ih.mpr (fun e=>h ((check_ok ..).mpr e))))


def parity (x : Nat) := !(check 2 x)

private theorem nextBit (x : Nat) : parity (x+1)= !(parity x) := by
  unfold parity
  cases e : check 2 x
  · rw [(check_ok ..).mpr ((odd x).mpr (fun t=>Bool.false_ne_true (e.symm.trans ((check_ok ..).mpr t))))]
    rfl
  rw [Bool.eq_false_iff.mpr (show ¬check 2 (x+1)=true from
    fun h=>(odd x).mp ((check_ok ..).mp h) ((check_ok ..).mp e))]
  rfl

theorem add_bit (a b : Nat) : parity (a+b)=Bool.xor (parity a) (parity b) := by
  induction b with
  | zero => change parity a=Bool.xor (parity a) false;cases parity a <;> rfl
  | succ b ih => rw [Nat.add_succ,nextBit,ih,nextBit];cases parity a <;> cases parity b <;> rfl

private theorem mix (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem same_bit (x y : Nat) : Same 2 x y ↔ parity x=parity y := by
  apply (same_ok (by decide) ..).trans
  change 2 ∣ x+1*y ↔ _
  rw [Nat.one_mul]
  have h : 2 ∣ x+y ↔ parity (x+y)=false := by
    apply (check_ok ..).symm.trans
    unfold parity
    cases check 2 (x+y)
    · exact ⟨fun t=>by contradiction,fun t=>by contradiction⟩
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  apply h.trans
  rw [add_bit]
  cases parity x <;> cases parity y <;> first | exact ⟨fun _=>rfl,fun _=>rfl⟩ | exact ⟨fun t=>by contradiction,fun t=>by contradiction⟩

/-- Bits in descending physical order, followed logically by one RHS bit.
Storage is concrete rather than a function retaining the source wiring. -/
structure Line where
  bits : List Bool
  rhs : Bool
deriving Repr

def tab (c : Row n) : (k : Nat) → k≤n → List Bool
  | 0,_ => []
  | k+1,l => c ⟨k,l⟩ :: tab c k (Nat.le_of_lt l)

def coeff (t : Claim n) : Row n :=
  fun i=>Bool.xor (parity (aggregate t.row.x i)) (parity (aggregate t.row.y i))

def pack (t : Claim n) : Line :=
  ⟨tab (coeff t) n (Nat.le_refl _),Bool.xor (parity t.left) (parity t.right)⟩

def xorList : List Bool → List Bool → List Bool
  | a::xs,b::ys => Bool.xor a b :: xorList xs ys
  | _,_ => []

def plus (a b : Line) : Line := ⟨xorList a.bits b.bits,Bool.xor a.rhs b.rhs⟩

theorem combine_ok (a b : Claim n) : pack (combine a b)=plus (pack a) (pack b) := by
  have h (k) (l : k≤n) :
      tab (coeff (combine a b)) k l=xorList (tab (coeff a) k l) (tab (coeff b) k l) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tab,tab,tab,xorList,ih]
      unfold coeff combine
      dsimp only [aggregate]
      rw [add_bit,add_bit,mix]
  unfold pack plus
  dsimp only
  rw [h]
  unfold combine
  dsimp only
  rw [add_bit,add_bit,mix]
#print axioms combine_ok

def dot (f : Row n) : (k : Nat) → k≤n → List Bool → Bool
  | k+1,l,a::xs => Bool.xor (dot f k (Nat.le_of_lt l) xs) (f ⟨k,l⟩ && a)
  | _,_,_ => false

def Satisfied (r : Line) (f : Row n) := dot f n (Nat.le_refl _) r.bits=r.rhs

theorem pack_ok (t : Claim n) (d : t.row.d=2) (f : Row n) :
    Satisfied (pack t) f ↔ Holds t f := by
  have h (k) (l : k≤n) : dot f k l (tab (coeff t) k l)=
      Bool.xor (parity (stock (payment (aggregate t.row.x) f) k l))
        (parity (stock (payment (aggregate t.row.y) f) k l)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tab,dot,ih,stock,stock,add_bit,add_bit]
      rw [mix (parity _) (parity (payment _ _ _)) (parity _) (parity (payment _ _ _))]
      unfold coeff payment
      cases f ⟨k,l⟩ <;> rfl
  have b := h n (Nat.le_refl _)
  change _ = Bool.xor (parity (total _)) (parity (total _)) at b
  rw [group_ok,group_ok] at b
  unfold Satisfied pack Holds
  dsimp only
  rw [b,d]
  apply Iff.trans _ (same_bit ..).symm
  rw [add_bit,add_bit]
  cases parity (value f t.row.x) <;> cases parity (value f t.row.y) <;>
    cases parity t.left <;> cases parity t.right <;>
    first | exact ⟨fun _=>rfl,fun _=>rfl⟩ | exact ⟨fun t=>by contradiction,fun t=>by contradiction⟩
#print axioms pack_ok

def getBit (i : Nat) : Nat → List Bool → Bool
  | k+1,b::xs => if i=k then b else getBit i k xs
  | _,_ => false

def hit (i : Fin n) (r : Line) := getBit i.val n r.bits

theorem hit_ok (i : Fin n) (t : Claim n) (d : t.row.d=2) :
    hit i (pack t)=bitAt t i := by
  have h (k) (l : k≤n) (lt : i.val<k) : getBit i.val k (tab (coeff t) k l)=coeff t i := by
    induction k with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ k ih =>
      rw [tab,getBit]
      split
      next e => rw [show (⟨k,l⟩ : Fin n)=i from Fin.ext e.symm]
      next e => exact ih _ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e)
  change getBit _ _ (tab _ _ _)=_
  rw [h n _ i.isLt]
  have a := discord_ok t.row.pos t.row.x t.row.y i
  change bitAt t i=false ↔ _ at a
  have b : bitAt t i=false ↔ parity (aggregate t.row.x i)=parity (aggregate t.row.y i) := by
    apply a.trans
    rw [d]
    exact same_bit .. 
  unfold coeff
  cases e : bitAt t i
  · rw [b.mp e]
    cases parity (aggregate t.row.y i) <;> rfl
  have ne : parity (aggregate t.row.x i)≠parity (aggregate t.row.y i) :=
    fun g=>Bool.false_ne_true ((b.mpr g).symm.trans e)
  cases x : parity (aggregate t.row.x i) <;> cases y : parity (aggregate t.row.y i) <;>
    first | rfl | exact False.elim (ne (x.trans y.symm))
#print axioms hit_ok

def sweep (i : Fin n) (p : Line) (rs : List Line) :=
  rs.map (fun t=>if hit i t then plus t p else t)

theorem sweep_ok (ts : List (Claim n)) (bin : Binary ts) (p : Claim n) (i : Fin n) :
    sweep i (pack p) (ts.map pack)=(reduced ts p i).map pack := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (if hit i (pack t) then plus (pack t) (pack p) else pack t) ::
      sweep i (pack p) (ts.map pack)=pack (clearAt p i t)::(reduced ts p i).map pack
    rw [ih (fun u h=>bin u (.tail _ h)),hit_ok i t (bin t (.head _))]
    unfold clearAt
    split
    · rw [combine_ok]
    rfl

def cells : List Line → Nat
  | [] => 0
  | r::rs => cells rs + (r.bits.length+1)

theorem line_size (t : Claim n) : (pack t).bits.length=n := by
  have h (k) (l : k≤n) : (tab (coeff t) k l).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [tab,List.length_cons,ih]
  exact h _ _

theorem exact_cells (ts : List (Claim n)) :
    cells (ts.map pack)=(n+1)*ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,cells,ih,line_size,List.length_cons,Nat.mul_succ]

theorem after_cells (ts : List (Claim n)) (bin : Binary ts) (p : Claim n) (i : Fin n) :
    cells (sweep i (pack p) (ts.map pack))=(n+1)*ts.length := by
  rw [sweep_ok ts bin,exact_cells]
  unfold reduced
  have len (xs : List (Claim n)) : (xs.map (clearAt p i)).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons t xs ih => exact congrArg Nat.succ ih
  rw [len]

theorem solution (ts : List (Claim n)) (bin : Binary ts) (f : Row n) :
    (∀ r,r∈ts.map pack → Satisfied r f) ↔ Fits ts f := by
  unfold Fits
  induction ts with
  | nil => exact ⟨fun _ _ h=> (nomatch h),fun _ _ h=> (nomatch h)⟩
  | cons t ts ih =>
    have a := pack_ok t (bin t (.head _)) f
    have b := ih (fun u h=>bin u (.tail _ h))
    constructor
    · intro h u g
      cases g with
      | head => exact a.mp (h _ (.head _))
      | tail _ m => exact b.mp (fun v l=>h v (.tail _ l)) _ m
    intro h r g
    cases g with
    | head => exact a.mpr (h _ (.head _))
    | tail _ m => exact b.mpr (fun v l=>h v (.tail _ l)) _ m
#print axioms sweep_ok
#print axioms line_size
#print axioms exact_cells
#print axioms after_cells
#print axioms solution
#eval let rs := [ab,bc,ac].map pack
      let us := sweep (n:=3) ⟨2,by decide⟩ (pack bc) rs
      let vs := sweep (n:=3) ⟨1,by decide⟩ (pack ab) us
      (cells rs,cells us,cells vs,vs)
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed
