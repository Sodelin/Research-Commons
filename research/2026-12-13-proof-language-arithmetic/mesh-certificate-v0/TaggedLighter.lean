import TaggedSplit
set_option autoImplicit false
namespace TaggedSplit.Lighter

private theorem cross (a b c d : Int) :
    (a-b)+(c-d) = (a+c)-(b+d) := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.neg_add,
      Int.add_assoc,←Int.add_assoc (-b),Int.add_comm (-b) c,Int.add_assoc c,Int.add_assoc]

private theorem telesc (a b c : Int) : (a-b)+(b-c)=a-c := by
  change (a-b)+(b+ -c)=a-c
  rw [← Int.add_assoc,Int.sub_add_cancel];rfl

private theorem share (a b t : Int) : (a-t)-(b-t)=a-b := by
  change (a-t)+ -(b-t)=a-b
  rw [Int.neg_sub,telesc]

theorem leaf {f : Nat → Int} {a b : Nat} {l u : Int} (ab : a≤b)
    (h : ∀ i, a≤i → i≤b → l≤f i ∧ f i≤u) :
    ((b:Int)-a)*l ≤ ticks f b-ticks f a ∧ ticks f b-ticks f a ≤ ((b:Int)-a)*u := by
  induction ab with
  | refl =>
    rw [Int.sub_self,Int.sub_self,Int.zero_mul,Int.zero_mul]
    exact ⟨Int.le_refl _,Int.le_refl _⟩
  | @step b ab ih =>
    have r := ih (fun i hi hj => h i hi (Nat.le.step hj))
    have y := h b ab (Nat.le_succ _)
    rw [ticks,Int.natCast_succ,Int.add_comm (b:Int),Int.add_sub_assoc,
        Int.add_mul,Int.add_mul,Int.one_mul,Int.one_mul,Int.add_comm (ticks f b),Int.add_sub_assoc]
    exact ⟨Int.add_le_add y.1 r.1,Int.add_le_add y.2 r.2⟩

theorem refine_bound {f : Nat → Int} {a b : Nat} {v e : Int}
    (h : Tagged f a b v e) :
    -e≤v-(ticks f b-ticks f a) ∧ v-(ticks f b-ticks f a)≤e := by
  induction h with
  | cell a b t l u at' tb h =>
    have ab := Nat.le_trans at' tb
    have r := leaf ab h
    have pos : 0≤(b:Int)-a := Int.sub_nonneg_of_le (Int.ofNat_le.mpr ab)
    have p := Int.mul_le_mul_of_nonneg_left (h t at' tb).1 pos
    have q := Int.mul_le_mul_of_nonneg_left (h t at' tb).2 pos
    rw [Int.mul_sub,Int.neg_sub]
    exact ⟨Int.sub_le_sub p r.2,Int.sub_le_sub q r.1⟩
  | @split a c b v e w d _ _ i j =>
    have k : v+w-(ticks f b-ticks f a) =
        (v-(ticks f c-ticks f a)) + (w-(ticks f b-ticks f c)) := by
      rw [cross,Int.add_comm (_ - _),telesc]
    rw [k,Int.neg_add]
    exact ⟨Int.add_le_add i.1 j.1,Int.add_le_add i.2 j.2⟩

theorem split_error {f : Nat → Int} {a c b : Nat} {v e w d z g : Int}
    (whole : Tagged f a b v e) (left : Tagged f a c w d) (right : Tagged f c b z g) :
    -(e+d+g)≤v-(w+z) ∧ v-(w+z)≤e+d+g := by
  have h := refine_bound whole
  have t := refine_bound (Tagged.split left right)
  have p := Int.sub_le_sub h.1 t.2
  have q := Int.sub_le_sub h.2 t.1
  rw [share] at p q
  rw [Int.sub_neg] at q
  rw [Int.add_assoc,Int.neg_add]
  exact ⟨p,q⟩

theorem narrow {f : Nat → Int} {a c b : Nat} {v e w d z g m D A B C : Int}
    (whole : Tagged f a b v e) (left : Tagged f a c w d) (right : Tagged f c b z g)
    (hm : 0<m) (hw : m*e≤A) (hl : m*d≤B) (hr : m*g≤C) (room : A+B+C<D) :
    0<D ∧ -D<m*(v-(w+z)) ∧ m*(v-(w+z))<D := by
  obtain ⟨p,q⟩ := split_error whole left right
  have x := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt hm)
  have y := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt hm)
  have z' : m*(e+d+g)<D := by
    rw [Int.mul_add,Int.mul_add]
    exact Int.lt_of_le_of_lt (Int.add_le_add (Int.add_le_add hw hl) hr) room
  rw [Int.mul_neg] at x
  have lo := Int.lt_of_lt_of_le (Int.neg_lt_neg z') x
  have hi := Int.lt_of_le_of_lt y z'
  refine ⟨Int.lt_of_not_ge ?_,lo,hi⟩
  exact fun hd => Int.not_le_of_gt (Int.lt_trans lo hi)
    (Int.le_trans hd (Int.neg_nonneg_of_nonpos hd))

#print axioms leaf
#print axioms refine_bound
#print axioms split_error
#print axioms narrow
theorem additivity {m : Int} (hm : 0<m)
    (D v w z : Nat → Nat → Nat → Int)
    (fine : ∃ I J K : Nat, ∀ i j k, I≤i → J≤j → K≤k →
      ∃ f a c b e d g,
      Tail a b (v i j k) e (D i j k) f m ∧
      Tail a c (w i j k) d (D i j k) f m ∧
      Tail c b (z i j k) g (D i j k) f m) :
    ∃ I J K : Nat, ∀ i j k, I≤i → J≤j → K≤k →
      let t := m*(v i j k-(w i j k+z i j k))
      0<D i j k ∧ -(D i j k)<t ∧ t<D i j k := by
  obtain ⟨I,J,K,h⟩ := fine
  refine ⟨I,J,K,?_⟩
  intro i j k hi hj hk
  obtain ⟨f,a,c,b,e,d,g,⟨s,u⟩,⟨t,x⟩,⟨r,y⟩⟩ := h i j k hi hj hk
  rw [Int.mul_assoc] at u x y
  refine narrow s t r hm (Int.le_refl _) (Int.le_refl _) (Int.le_refl _) ?_
  apply Int.lt_of_mul_lt_mul_left (a := 3) _ (by decide)
  rw [Int.mul_add,Int.mul_add]
  have three (a : Int) : 3*a=a+a+a := by
    rw [show (3:Int)=1+1+1 by rfl,Int.add_mul,Int.add_mul,Int.one_mul]
  rw [three (D i j k)]
  exact Int.add_lt_add (Int.add_lt_add u x) y

#print axioms additivity
end TaggedSplit.Lighter
