import PowerTable
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed
variable {n : Nat}

def blank (n : Nat) : Line := ⟨List.replicate n false,false⟩
def sumMask (n : Nat) : List Line → List Bool → Line
  | r::rs,b::bs => if b then plus r (sumMask n rs bs) else sumMask n rs bs
  | _,_ => blank n

def checkMask (n : Nat) (rs : List Line) (bs : List Bool) : Bool :=
  decide (bs.length=rs.length) && (sumMask n rs bs).rhs &&
    decide ((sumMask n rs bs).bits=List.replicate n false)

private theorem mix (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem zeros (k : Nat) : (List.replicate k false).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.length_cons,ih]

private theorem blank_dot (f : Row n) (k) (h : k≤n) :
    dot f k h (List.replicate k false)=false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,dot,ih];cases f ⟨k,h⟩ <;> rfl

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

private theorem holdsSum (rs : List Line) (f : Row n) (bs : List Bool)
    (valid : ∀ r,r∈rs → r.bits.length=n ∧ Satisfied r f) :
    (sumMask n rs bs).bits.length=n ∧ Satisfied (sumMask n rs bs) f := by
  induction rs generalizing bs with
  | nil => exact ⟨zeros _,blank_dot ..⟩
  | cons a rs ih =>
    cases bs with
    | nil => exact ⟨zeros _,blank_dot ..⟩
    | cons b bs =>
      obtain ⟨u,v⟩ := valid a (.head _)
      obtain ⟨l,r⟩ := ih bs (fun j h=>valid j (.tail _ h))
      rw [sumMask]
      split
      · obtain ⟨w,g⟩ := combine_dot f n (Nat.le_refl _) _ _ u l
        unfold Satisfied at v r
        rw [v,r] at g
        exact ⟨w,g⟩
      exact ⟨l,r⟩

theorem check_sound (ts : List (Claim n)) (bin : Binary ts) (bs : List Bool)
    (ok : checkMask n (ts.map pack) bs=true) : ∀ f,¬Fits ts f := by
  intro f yes
  have sz (xs : List (Claim n)) : ∀ r,r∈xs.map pack → r.bits.length=n := by
    induction xs with
    | nil => intro _ h;contradiction
    | cons t xs ih =>
      intro r h
      cases h with
      | head => exact line_size t
      | tail _ m => exact ih r m
  have u := (holdsSum (ts.map pack) f bs (fun r m=>⟨sz ts r m,(solution ts bin f).mpr yes r m⟩)).2
  unfold Satisfied at u
  unfold checkMask at ok
  by_cases e : (sumMask n (ts.map pack) bs).bits=List.replicate n false
  · rw [e,blank_dot] at u
    rw [←u] at ok
    cases b : decide (bs.length=(ts.map pack).length) <;> rw [b] at ok <;> contradiction
  rw [decide_eq_false e] at ok
  cases b : (decide (bs.length=(ts.map pack).length) && (sumMask n (ts.map pack) bs).rhs) <;> rw [b] at ok <;> contradiction
#print axioms check_sound

private theorem xorRed (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor a c)=Bool.xor b c := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem insert (a b c : Bool) :
    Bool.xor b (Bool.xor a c)=Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem laws (a b c : Line) (e : a.bits.length=b.bits.length)
    (g : a.bits.length=c.bits.length) :
    plus (plus a b) (plus a c)=plus b c ∧
    plus b (plus a c)=plus a (plus b c) ∧
    plus (plus a b) c=plus a (plus b c) := by
  have t (x y z : List Bool) (h : x.length=y.length) (l : x.length=z.length) :
      xorList (xorList x y) (xorList x z)=xorList y z ∧
      xorList y (xorList x z)=xorList x (xorList y z) ∧
      xorList (xorList x y) z=xorList x (xorList y z) := by
    induction x generalizing y z with
    | nil => cases y <;> cases z <;> first | exact ⟨rfl,rfl,rfl⟩ | contradiction
    | cons x xs ih =>
      cases y with
      | nil => contradiction
      | cons y ys =>
        cases z with
        | nil => contradiction
        | cons z zs =>
          obtain ⟨u,v,w⟩ := ih ys zs (Nat.succ.inj h) (Nat.succ.inj l)
          dsimp only [xorList]
          rw [u,v,w,xorRed,insert,Bool.xor_assoc]
          exact ⟨rfl,rfl,rfl⟩
  obtain ⟨u,v,w⟩ := t _ _ _ e g
  dsimp only [plus]
  rw [u,v,w,xorRed,insert,Bool.xor_assoc]
  exact ⟨rfl,rfl,rfl⟩

def Wide (n : Nat) (rs : List Line) := ∀ r,r∈rs → r.bits.length=n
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

theorem linear (rs : List Line) (w : Wide n rs) (bs cs : List Bool)
    (l : bs.length=rs.length) (m : cs.length=rs.length) :
    (xorList bs cs).length=rs.length ∧
    sumMask n rs (xorList bs cs)=plus (sumMask n rs bs) (sumMask n rs cs) := by
  induction rs generalizing bs cs with
  | nil =>
    cases bs <;> cases cs <;> try contradiction
    have z (k : Nat) : xorList (List.replicate k false) (List.replicate k false)=List.replicate k false := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ,xorList,ih];rfl
    dsimp only [sumMask,plus,blank];rw [z];exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        have v : Wide n rs := fun a h=>w a (.tail _ h)
        obtain ⟨u,t⟩ := ih v bs cs (Nat.succ.inj l) (Nat.succ.inj m)
        obtain ⟨a,e,g⟩ := laws r _ _ ((w _ (.head _)).trans (size rs v bs).symm)
          ((w _ (.head _)).trans (size rs v cs).symm)
        rw [xorList,List.length_cons,u,sumMask,t,sumMask,sumMask]
        refine ⟨rfl,?_⟩
        cases b <;> cases c
        · rfl
        · exact e.symm
        · exact g.symm
        exact a.symm
#print axioms linear

theorem mask_length (rs : List Line) (bs : List Bool) (ok : checkMask n rs bs=true) :
    bs.length=rs.length := by
  unfold checkMask at ok
  by_cases h : bs.length=rs.length
  · exact h
  rw [decide_eq_false h] at ok
  contradiction
#print axioms mask_length
#eval let rs := [ab,bc,ac].map pack
      [[true,true,true],[true,true,false],[false,false,false],[true,true,true,false]].map (checkMask 3 rs)
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed
