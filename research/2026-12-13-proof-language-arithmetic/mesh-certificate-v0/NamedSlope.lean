import SortedMovingCut
set_option autoImplicit false
namespace NamedSlope
open ModulusZone RelationalTail WindowSlope SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (delta Same)
open OrderedNames (low high Available)
open MovingWindow (Regular witness)
open NamedGraph (Agree)

variable {D : Value → Prop} {G : Value → Value → Prop} {M : Int}
variable {A B X Y F : Family} {a b l u r s z w : Value} {n : Nat}

-- The positive-width quotient is tied to the very same two rational
-- endpoints and certified reading used for the moving integral.
def Quotients (D : Value → Prop) (G : Value → Value → Prop) (A B : Family) : Family :=
  fun n z => ∃ a b w, Late (low A B) n a ∧ Late (high A B) n b ∧
    Late (MovingNames.guard D (witness G) a b) n w ∧ lt a b ∧ Same (area a b z) w

def Trap (G : Value → Value → Prop) (X Y : Family) :=
  ∀ l u, Lower Y l → Upper Y u → ∃ r s, Lower X r ∧ Upper X s ∧ Band G r s l u

def Inside (F : Family) (r s : Value) := Lower F r ∧ Upper F s

theorem from_name (h : Quotients D G A B n z) :
    ∃ a b w, SortedMovingCut.name D G A B n w ∧ lt a b ∧ Same (area a b z) w := by
  obtain ⟨a,b,w,i,j,t,ab,e⟩ := h
  exact ⟨a,b,w,⟨a,b,i,j,t⟩,ab,e⟩

private theorem cancel (h : lt a b) (t : le (area a b l) (area a b u)) : le l u := by
  have d : 0<delta b a := (gap _ _).mp h
  dsimp only [le,area] at t
  rw [slide (delta b a) l.v,slide (delta b a) u.v,switch l.v,switch u.v] at t
  exact unscale (mulPos b.pos a.pos) (unscale d t)

private theorem trans {x y : Value} {z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

private theorem weakSame {x y : Value} (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e]
  exact refl _



theorem finite (h : Band G r s l u) (ra : le r a) (bs : le b s)
    (t : Late (MovingNames.guard D (witness G) a b) n w)
    (ab : lt a b) (e : Same (area a b z) w) : le l z ∧ le z u := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,i⟩,_⟩ := t
  have d := band (subband h ra bs) i
  exact ⟨cancel ab (trans d.1 (weakSame (show Same w (area a b z) from e.symm))),
    cancel ab (trans (weakSame e) d.2)⟩

private theorem inside (h : Inside F r s) :
    ∃ n, ∀ x, Late F n x → le r x ∧ le x s := by
  obtain ⟨⟨i,hi,n,f⟩,⟨j,hj,m,g⟩⟩ := h
  exact ⟨n+m,fun x hx => ⟨weak (RelationalTail.pos hi (f x (lower_cutoff (Nat.le_add_right _ _) hx))),
    weak (RelationalTail.pos hj (g x (lower_cutoff (Nat.le_add_left _ _) hx)))⟩⟩

theorem eventual (h : Band G r s l u) (i : Inside A r s) (j : Inside B r s) :
    ∃ n, ∀ z, Late (Quotients D G A B) n z → le l z ∧ le z u := by
  obtain ⟨m,f⟩ := inside i
  obtain ⟨n,g⟩ := inside j
  refine ⟨m+n,?_⟩
  rintro z ⟨k,hk,a,b,w,⟨p,hp,_,_,ha⟩,⟨q,hq,_,_,hb⟩,t,ab,e⟩
  have a' := Nat.le_trans hk hp
  have b' := Nat.le_trans hk hq
  refine finite h ?_ ?_ t ab e
  · cases ha with
    | inl y => exact (f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) a') y.1)).1
    | inr y => exact (g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) a') y.2)).1
  · cases hb with
    | inl y => exact (g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) b') y.2)).2
    | inr y => exact (f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) b') y.1)).2

private theorem divide (ab : lt a b) (w : Value) : ∃ z, Same (area a b z) w := by
  have d : 0<delta b a := (gap _ _).mp ab
  refine ⟨⟨w.v*(b.d*a.d),w.d*delta b a,mulPos w.pos d⟩,?_⟩
  dsimp only [Same,area]
  rw [slide,slide w.v,switch (delta b a) w.v,switch (delta b a) (b.d*a.d),
    timesComm (delta b a) w.d]

theorem available (reg : Regular D G M) (i : Available D A) (j : Available D B)
    {p : Value} (h : Upper A p) (g : Lower B p) : Supply (Quotients D G A B) := by
  obtain ⟨m,t⟩ := OrderedNames.eventually_ordered h g
  intro n
  obtain ⟨a,ha,da⟩ := i (n+m)
  obtain ⟨b,hb,db⟩ := j (n+m)
  have ab := t a b (lower_cutoff (Nat.le_add_left _ _) ha) (lower_cutoff (Nat.le_add_left _ _) hb)
  have o : OrderedNames.Ordered A B n a b :=
    ⟨weak ab,.inl ⟨lower_cutoff (Nat.le_add_right _ _) ha,lower_cutoff (Nat.le_add_right _ _) hb⟩⟩
  obtain ⟨s,c,_⟩ := reg a b da db (weak ab)
  obtain ⟨w,t⟩ := MovingWindow.supply s c n
  obtain ⟨z,e⟩ := divide (a:=a) (b:=b) ab w
  exact ⟨z,n,Nat.le_refl _,a,b,w,⟨n,Nat.le_refl _,b,o⟩,⟨n,Nat.le_refl _,a,o⟩,
    ⟨n,Nat.le_refl _,da,db,weak ab,t⟩,ab,e⟩

#print axioms finite
#print axioms eventual
#print axioms available

private theorem narrowL (sy : Supply Y) (cy : Cauchy Y) (h : Lower Y l) :
    ∃ l', lt l l' ∧ Lower Y l' := by
  obtain ⟨k,hk,n,t⟩ := h
  have e := mulPos (positive 1) hk
  have d := mulPos (positive 1) e
  obtain ⟨m,g⟩ := cy _ d
  obtain ⟨x,i⟩ := sy (n+m)
  obtain ⟨u,v⟩ := halve (t _ (lower_cutoff (Nat.le_add_right _ _) i))
  exact ⟨_,RelationalTail.pos e u,_,d,m,fun y j =>
    (RelationalTail.split v y).resolve_right (g _ _ (lower_cutoff (Nat.le_add_left _ _) i) j)⟩

private theorem narrowU (sy : Supply Y) (cy : Cauchy Y) (h : Upper Y u) :
    ∃ u', lt u' u ∧ Upper Y u' := by
  obtain ⟨k,hk,n,t⟩ := h
  have e := mulPos (positive 1) hk
  have d := mulPos (positive 1) e
  obtain ⟨m,g⟩ := cy _ d
  obtain ⟨x,i⟩ := sy (n+m)
  obtain ⟨u,v⟩ := halve (t _ (lower_cutoff (Nat.le_add_right _ _) i))
  exact ⟨_,RelationalTail.pos e v,_,d,m,fun y j =>
    (RelationalTail.split u y).resolve_left (g _ _ j (lower_cutoff (Nat.le_add_left _ _) i))⟩

private theorem one (x : Int) : x*1=x := by
  have e := next 0 x
  change 1*x=0*x+x at e
  rw [zeroTimes,comm 0,Int.add_zero] at e
  rw [timesComm]
  exact e

private theorem gapSep {p q : Value} (h : lt p q) : Sep (p.d*q.d) p q := by
  have d := scale (mulPos p.pos q.pos)
    (show 1≤q.v*p.d-p.v*q.d from (gap _ _).mp h)
  rw [one] at d
  exact d


theorem all_secants (D : Value → Prop) (h : Trap G X Y)
    (sy : Supply Y) (cy : Cauchy Y) (lo : Lower Y l) (hi : Upper Y u) :
    ∃ r s, Inside X r s ∧ ∀ A B, Inside A r s → Inside B r s →
      Lower (Quotients D G A B) l ∧ Upper (Quotients D G A B) u := by
  obtain ⟨i,a,d⟩ := narrowL sy cy lo
  obtain ⟨j,b,e⟩ := narrowU sy cy hi
  obtain ⟨r,s,rx,xs,t⟩ := h _ _ d e
  refine ⟨r,s,⟨rx,xs⟩,?_⟩
  intro A B f g
  obtain ⟨n,p⟩ := eventual (D:=D) t f g
  have k := mulPos (positive 1) (mulPos l.pos i.pos)
  have m := mulPos (positive 1) (mulPos j.pos u.pos)
  exact ⟨⟨_,k,n,fun z w => (RelationalTail.split (gapSep a) z).resolve_right (fun v =>
    noLt (p z w).1 (RelationalTail.pos k v))⟩,
    ⟨_,m,n,fun z w => (RelationalTail.split (gapSep b) z).resolve_left (fun v =>
    noLt (p z w).2 (RelationalTail.pos m v))⟩⟩

theorem completed (reg : Regular D G M) (hm : 0<M) (h : Trap G X Y)
    (sy : Supply Y) (cy : Cauchy Y) (lo : Lower Y l) (hi : Upper Y u) :
    ∃ r s, Inside X r s ∧ ∀ A B, Inside A r s → Inside B r s →
      Available D A → Available D B → Cauchy A → Cauchy B → Below A B →
      ∀ p, Upper A p → Lower B p →
      CutShape.IsCut (SortedMovingCut.name D G A B) ∧
      Supply (Quotients D G A B) ∧
      Lower (Quotients D G A B) l ∧ Upper (Quotients D G A B) u := by
  obtain ⟨r,s,i,t⟩ := all_secants D h sy cy lo hi
  exact ⟨r,s,i,fun A B a b da db ca cb ab _ p q =>
    ⟨SortedMovingCut.cut reg hm da db ca cb ab,available reg da db p q,t A B a b⟩⟩
#print axioms all_secants
#print axioms completed
end NamedSlope
