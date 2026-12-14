import Init
import Init.Omega
set_option autoImplicit false
namespace TaggedSplit

-- Cleared rational abscissae and ordinates. Each leaf has its own tag,
-- local floor and ceiling. Splits on different trees need not coincide.
inductive Tagged (f : Nat → Int) : Nat → Nat → Int → Int → Prop
  | cell (a b t : Nat) (l u : Int) (ht : a≤t) (hb : t≤b)
      (localBand : ∀ i, a≤i → i≤b → l≤f i ∧ f i≤u) :
      Tagged f a b (((b:Int)-a)*f t) (((b:Int)-a)*(u-l))
  | split {a c b : Nat} {v e w d : Int} :
      Tagged f a c v e → Tagged f c b w d → Tagged f a b (v+w) (e+d)

-- Refinement to the same atomic left tags; no integral is supplied.
def ticks (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => ticks f n + f n

namespace Bare

private abbrev δ := Int.subNatNat

private theorem step (a b : Nat) : δ (a+1) (b+1)=δ a b := by
  unfold δ Int.subNatNat
  rw [Nat.succ_sub_succ,Nat.succ_sub_succ]

private theorem shift (a b k : Nat) : δ (a+k) (b+k)=δ a b := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step _ _).trans ih

private theorem plus (a : Nat) : δ a 0=Int.ofNat a := by
  unfold δ Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem minus (b : Nat) : δ 0 (b+1)=Int.negSucc b := rfl

private theorem repr (x : Int) : ∃ a b : Nat, x=δ a b := by
  cases x with
  | ofNat n => exact ⟨n,0,(plus n).symm⟩
  | negSucc n => exact ⟨0,n+1,rfl⟩

private theorem opp (a b : Nat) : -δ a b=δ b a := by
  induction a generalizing b with
  | zero => cases b with
    | zero => rfl
    | succ b => rw [plus]; rfl
  | succ a ih => cases b with
    | zero => rw [plus];rfl
    | succ b => rw [step,step,ih]

private theorem add_comm (x y : Int) : x+y=y+x := by
  cases x with
  | ofNat a => cases y with
    | ofNat b => exact congrArg Int.ofNat (Nat.add_comm a b)
    | negSucc b => rfl
  | negSucc a => cases y with
    | ofNat b => rfl
    | negSucc b => exact congrArg Int.negSucc (congrArg Nat.succ (Nat.add_comm a b))

private theorem plusAdd (a c d : Nat) : Int.ofNat a+δ c d=δ (a+c) d := by
  induction c generalizing d with
  | zero => cases d with
    | zero => exact (plus a).symm
    | succ d => rfl
  | succ c ih => cases d with
    | zero => rw [plus,plus]; rfl
    | succ d => rw [step,show a+c.succ=(a+c).succ by rfl,step,ih]

private theorem minusAdd (b c d : Nat) : Int.negSucc b+δ c d=δ c (b+1+d) := by
  induction c generalizing d with
  | zero => cases d with
    | zero => rfl
    | succ d => rw [Nat.succ_add];rfl
  | succ c ih => cases d with
    | zero => rw [plus]; rfl
    | succ d => rw [step,show b+1+d.succ=(b+1+d).succ by rfl,step,ih]

private theorem join (a b c d : Nat) : δ a b + δ c d=δ (a+c) (b+d) := by
  induction a generalizing b with
  | zero => cases b with
    | zero => rw [Nat.zero_add,Nat.zero_add,plus,plusAdd,Nat.zero_add]
    | succ b => rw [Nat.zero_add,minus,minusAdd]
  | succ a ih => cases b with
    | zero => rw [plus,plusAdd,Nat.zero_add]
    | succ b => rw [step,Nat.succ_add,Nat.succ_add,step,ih]

private theorem add_assoc (x y z : Int) : x+y+z=x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := repr x
  obtain ⟨c,d,rfl⟩ := repr y
  obtain ⟨e,f,rfl⟩ := repr z
  rw [join,join,join,join,Nat.add_assoc,Nat.add_assoc]

private theorem neg_add {x y : Int} : -(x+y) = -x + -y := by
  obtain ⟨a,b,rfl⟩ := repr x
  obtain ⟨c,d,rfl⟩ := repr y
  rw [join,opp,opp,opp,join]

private theorem sub_self (x : Int) : x-x=0 := by
  obtain ⟨a,b,rfl⟩ := repr x
  rw [Int.sub_eq_add_neg,opp,join,Nat.add_comm a,← Nat.zero_add (b+a),shift];rfl

private theorem zero_add (x : Int) : 0+x=x := (add_comm _ _).trans (Int.add_zero _)
private theorem sub_add_cancel (x y : Int) : x-y+y=x := by
  rw [Int.sub_eq_add_neg,add_assoc,add_comm (-y),←Int.sub_eq_add_neg,sub_self,Int.add_zero]
private theorem add_sub_assoc (x y z : Int) : x+y-z=x+(y-z) := add_assoc _ _ _
private theorem neg_sub (x y : Int) : -(x-y)=y-x := by
  rw [Int.sub_eq_add_neg,neg_add,Int.neg_neg,add_comm]; rfl
private theorem sub_neg (x y : Int) : x- -y=x+y := by rw [Int.sub_eq_add_neg,Int.neg_neg]

private theorem mul_comm (x y : Int) : x*y=y*x := by
  cases x with
  | ofNat a => cases y with
    | ofNat b => exact congrArg Int.ofNat (Nat.mul_comm a b)
    | negSucc b => exact congrArg Int.negOfNat (Nat.mul_comm a (b+1))
  | negSucc a => cases y with
    | ofNat b => exact congrArg Int.negOfNat (Nat.mul_comm (a+1) b)
    | negSucc b => exact congrArg Int.ofNat (Nat.mul_comm (a+1) (b+1))

private theorem zero_mul (x : Int) : 0*x=0 := (mul_comm _ _).trans (Int.mul_zero _)

private theorem scale (k a b : Nat) : Int.ofNat k * δ a b = δ (k*a) (k*b) := by
  induction a generalizing b with
  | zero => cases b with
    | zero => rfl
    | succ b =>
      change Int.negOfNat (k*(b+1))=δ 0 (k*(b+1))
      rw [←opp,plus];rfl
  | succ a ih => cases b with
    | zero => rw [plus,Nat.mul_zero,plus];rfl
    | succ b => rw [step,Nat.mul_succ,Nat.mul_succ,shift,ih]

private theorem neg_mul (x y : Int) : (-x)*y= -(x*y) := by
  cases x with
  | ofNat a => cases a with
    | zero => change (0:Int)*y= -(0*y); rw [zero_mul];rfl
    | succ a => cases y with
      | ofNat b => rfl
      | negSucc b => exact (Int.neg_neg (Int.ofNat ((a+1)*(b+1)))).symm
  | negSucc a => cases y with
    | ofNat b => exact (Int.neg_neg (Int.ofNat ((a+1)*b))).symm
    | negSucc b => rfl

private theorem mul_neg (x y : Int) : x*(-y)= -(x*y) := by rw [mul_comm,neg_mul,mul_comm]

private theorem mul_add (x y z : Int) : x*(y+z)=x*y+x*z := by
  have nat (k : Nat) : Int.ofNat k*(y+z)=Int.ofNat k*y+Int.ofNat k*z := by
    obtain ⟨a,b,rfl⟩ := repr y
    obtain ⟨c,d,rfl⟩ := repr z
    rw [join,scale,scale,scale,join,Nat.mul_add,Nat.mul_add]
  cases x with
  | ofNat k => exact nat k
  | negSucc k =>
    change (-Int.ofNat (k+1))*(y+z)=(-Int.ofNat (k+1))*y+(-Int.ofNat (k+1))*z
    rw [neg_mul,neg_mul,neg_mul,nat,neg_add]

private theorem add_mul (x y z : Int) : (x+y)*z=x*z+y*z := by
  rw [mul_comm,mul_add,mul_comm z x,mul_comm z y]

private theorem mul_sub (x y z : Int) : x*(y-z)=x*y-x*z := by
  rw [Int.sub_eq_add_neg,mul_add,mul_neg];rfl

private theorem of_nonneg {x : Int} (h : Int.NonNeg x) : ∃ n, x=Int.ofNat n := by
  cases h with | mk n => exact ⟨n,rfl⟩

private theorem difference {x y : Int} : x≤y ↔ ∃ n, y=x+Int.ofNat n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := of_nonneg (x:=y-x) h
    exact ⟨n,by rw [←hn,add_comm,sub_add_cancel]⟩
  · rintro ⟨n,rfl⟩
    change Int.NonNeg (x+Int.ofNat n-x)
    rw [add_comm,add_sub_assoc,sub_self,Int.add_zero]
    exact Int.NonNeg.mk n

private theorem pos {x : Int} (h : 0≤x) : ∃ n, x=Int.ofNat n := by
  obtain ⟨n,hn⟩ := difference.mp h
  exact ⟨n,hn.trans (zero_add _)⟩

private theorem ofNat_le {a b : Nat} (h : a≤b) : (a:Int)≤b := difference.mpr (Nat.le.dest h |>.elim
  fun n hn => ⟨n,by rw [←hn];rfl⟩)

private theorem le_refl (x : Int) : x≤x := difference.mpr ⟨0,(Int.add_zero x).symm⟩

private theorem le_trans {x y z : Int} (h : x≤y) (k : y≤z) : x≤z := by
  obtain ⟨a,rfl⟩ := difference.mp h
  obtain ⟨b,rfl⟩ := difference.mp k
  exact difference.mpr ⟨a+b,add_assoc _ _ _⟩

private theorem add_le_add {x y z w : Int} (h : x≤y) (k : z≤w) : x+z≤y+w := by
  obtain ⟨a,rfl⟩ := difference.mp h
  obtain ⟨b,rfl⟩ := difference.mp k
  apply difference.mpr
  refine ⟨a+b,?_⟩
  rw [add_assoc,←add_assoc (Int.ofNat a),add_comm (Int.ofNat a) z,add_assoc z,add_assoc x];rfl

private theorem neg_le_neg {x y : Int} (h : x≤y) : -y≤ -x := by
  change Int.NonNeg (-x- -y)
  rw [sub_neg,add_comm]
  exact h

private theorem sub_le_sub {x y z w : Int} (h : x≤y) (k : z≤w) : x-w≤y-z :=
  add_le_add h (neg_le_neg k)

private theorem sub_nonneg_of_le {x y : Int} (h : x≤y) : 0≤y-x := by
  have k := sub_le_sub h (le_refl x)
  rw [sub_self] at k
  exact k

private theorem neg_nonneg_of_nonpos {x : Int} (h : x≤0) : 0≤ -x := neg_le_neg h

private theorem mul_le_mul_of_nonneg_left {x y z : Int} (h : x≤y) (k : 0≤z) : z*x≤z*y := by
  obtain ⟨a,rfl⟩ := difference.mp h
  obtain ⟨b,rfl⟩ := pos k
  exact difference.mpr ⟨b*a,mul_add _ _ _⟩

private theorem le_of_lt {x y : Int} (h : x<y) : x≤y :=
  le_trans (difference.mpr ⟨1,rfl⟩) h
private theorem lt_of_le_of_lt {x y z : Int} (h : x≤y) (k : y<z) : x<z :=
  le_trans (add_le_add h (le_refl 1)) k
private theorem lt_of_lt_of_le {x y z : Int} (h : x<y) (k : y≤z) : x<z := le_trans h k
private theorem lt_trans {x y z : Int} (h : x<y) (k : y<z) : x<z := le_trans h (le_of_lt k)
private theorem neg_lt_neg {x y : Int} (h : x<y) : -y< -x := by
  change Int.NonNeg (-x-(-y+1))
  rw [Int.sub_eq_add_neg,neg_add,Int.neg_neg,←add_assoc,add_comm (-x),add_assoc,←neg_add]
  exact h

private theorem add_lt_add {x y z w : Int} (h : x<y) (k : z<w) : x+z<y+w := by
  change x+z+1≤y+w
  rw [add_comm x z,add_assoc,add_comm]
  exact add_le_add h (le_of_lt k)

private theorem not_le_of_gt {x y : Int} (h : x<y) (k : y≤x) : False := by
  have t := sub_le_sub (le_trans (show x+1≤y from h) k) (le_refl x)
  rw [sub_self,add_comm x,add_sub_assoc,sub_self,Int.add_zero] at t
  change Int.NonNeg (Int.negSucc 0) at t
  cases t

private theorem lt_of_not_ge {x y : Int} (h : ¬ y≤x) : x<y := by
  generalize e : x-y=d
  cases d with
  | ofNat n => exact False.elim (h (show Int.NonNeg (x-y) from e.symm ▸ Int.NonNeg.mk n))
  | negSucc n =>
    change Int.NonNeg (y-(x+1))
    rw [Int.sub_eq_add_neg,neg_add,←add_assoc]
    change Int.NonNeg ((y-x)+ -1)
    rw [←neg_sub x y,e]
    change Int.NonNeg (δ (n+1) (0+1))
    rw [step,plus]
    exact Int.NonNeg.mk n

private theorem lt_of_mul_lt_mul_left {a b c : Int} (w : a*b<a*c) (h : 0≤a) : b<c :=
  lt_of_not_ge (fun k => not_le_of_gt w (mul_le_mul_of_nonneg_left k h))

end Bare

private theorem cross (a b c d : Int) :
    (a-b)+(c-d) = (a+c)-(b+d) := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,Bare.neg_add,
      Bare.add_assoc,←Bare.add_assoc (-b),Bare.add_comm (-b) c,Bare.add_assoc c,Bare.add_assoc]

private theorem telesc (a b c : Int) : (a-b)+(b-c)=a-c := by
  change (a-b)+(b+ -c)=a-c
  rw [← Bare.add_assoc,Bare.sub_add_cancel];rfl

private theorem share (a b t : Int) : (a-t)-(b-t)=a-b := by
  change (a-t)+ -(b-t)=a-b
  rw [Bare.neg_sub,telesc]

theorem leaf {f : Nat → Int} {a b : Nat} {l u : Int} (ab : a≤b)
    (h : ∀ i, a≤i → i≤b → l≤f i ∧ f i≤u) :
    ((b:Int)-a)*l ≤ ticks f b-ticks f a ∧ ticks f b-ticks f a ≤ ((b:Int)-a)*u := by
  induction ab with
  | refl =>
    rw [Bare.sub_self,Bare.sub_self,Bare.zero_mul,Bare.zero_mul]
    exact ⟨Bare.le_refl _,Bare.le_refl _⟩
  | @step b ab ih =>
    have r := ih (fun i hi hj => h i hi (Nat.le.step hj))
    have y := h b ab (Nat.le_succ _)
    rw [ticks,Int.natCast_succ,Bare.add_comm (b:Int),Bare.add_sub_assoc,
        Bare.add_mul,Bare.add_mul,Int.one_mul,Int.one_mul,Bare.add_comm (ticks f b),Bare.add_sub_assoc]
    exact ⟨Bare.add_le_add y.1 r.1,Bare.add_le_add y.2 r.2⟩

theorem refine_bound {f : Nat → Int} {a b : Nat} {v e : Int}
    (h : Tagged f a b v e) :
    -e≤v-(ticks f b-ticks f a) ∧ v-(ticks f b-ticks f a)≤e := by
  induction h with
  | cell a b t l u at' tb h =>
    have ab := Nat.le_trans at' tb
    have r := leaf ab h
    have pos : 0≤(b:Int)-a := Bare.sub_nonneg_of_le (Bare.ofNat_le ab)
    have p := Bare.mul_le_mul_of_nonneg_left (h t at' tb).1 pos
    have q := Bare.mul_le_mul_of_nonneg_left (h t at' tb).2 pos
    rw [Bare.mul_sub,Bare.neg_sub]
    exact ⟨Bare.sub_le_sub p r.2,Bare.sub_le_sub q r.1⟩
  | @split a c b v e w d _ _ i j =>
    have k : v+w-(ticks f b-ticks f a) =
        (v-(ticks f c-ticks f a)) + (w-(ticks f b-ticks f c)) := by
      rw [cross,Bare.add_comm (_ - _),telesc]
    rw [k,Bare.neg_add]
    exact ⟨Bare.add_le_add i.1 j.1,Bare.add_le_add i.2 j.2⟩

theorem split_error {f : Nat → Int} {a c b : Nat} {v e w d z g : Int}
    (whole : Tagged f a b v e) (left : Tagged f a c w d) (right : Tagged f c b z g) :
    -(e+d+g)≤v-(w+z) ∧ v-(w+z)≤e+d+g := by
  have h := refine_bound whole
  have t := refine_bound (Tagged.split left right)
  have p := Bare.sub_le_sub h.1 t.2
  have q := Bare.sub_le_sub h.2 t.1
  rw [share] at p q
  rw [Bare.sub_neg] at q
  rw [Bare.add_assoc,Bare.neg_add]
  exact ⟨p,q⟩

theorem narrow {f : Nat → Int} {a c b : Nat} {v e w d z g m D A B C : Int}
    (whole : Tagged f a b v e) (left : Tagged f a c w d) (right : Tagged f c b z g)
    (hm : 0<m) (hw : m*e≤A) (hl : m*d≤B) (hr : m*g≤C) (room : A+B+C<D) :
    0<D ∧ -D<m*(v-(w+z)) ∧ m*(v-(w+z))<D := by
  obtain ⟨p,q⟩ := split_error whole left right
  have x := Bare.mul_le_mul_of_nonneg_left p (Bare.le_of_lt hm)
  have y := Bare.mul_le_mul_of_nonneg_left q (Bare.le_of_lt hm)
  have z' : m*(e+d+g)<D := by
    rw [Bare.mul_add,Bare.mul_add]
    exact Bare.lt_of_le_of_lt (Bare.add_le_add (Bare.add_le_add hw hl) hr) room
  rw [Bare.mul_neg] at x
  have lo := Bare.lt_of_lt_of_le (Bare.neg_lt_neg z') x
  have hi := Bare.lt_of_le_of_lt y z'
  refine ⟨Bare.lt_of_not_ge ?_,lo,hi⟩
  exact fun hd => Bare.not_le_of_gt (Bare.lt_trans lo hi)
    (Bare.le_trans hd (Bare.neg_nonneg_of_nonpos hd))

#print axioms leaf
#print axioms refine_bound
#print axioms split_error
#print axioms narrow
-- At each joint comparison, clear all the rational stocks together.
-- f and the three endpoints can vary with this clearance.
def Tail (a b : Nat) (v e : Int) (D : Int) (f : Nat → Int) (m : Int) :=
  Tagged f a b v e ∧ 3*m*e<D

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
  have threeProd (a b : Int) : 3*a*b=3*(a*b) := by
    rw [show (3:Int)=1+1+1 by rfl,Bare.add_mul,Bare.add_mul,Int.one_mul,
        Bare.add_mul,Bare.add_mul,Bare.add_mul,Bare.add_mul,Int.one_mul,Int.one_mul]
  rw [threeProd] at u x y
  refine narrow s t r hm (Bare.le_refl _) (Bare.le_refl _) (Bare.le_refl _) ?_
  apply Bare.lt_of_mul_lt_mul_left (a := 3) _ (by decide)
  rw [Bare.mul_add,Bare.mul_add]
  have three (a : Int) : 3*a=a+a+a := by
    rw [show (3:Int)=1+1+1 by rfl,Bare.add_mul,Bare.add_mul,Int.one_mul]
  rw [three (D i j k)]
  exact Bare.add_lt_add (Bare.add_lt_add u x) y

#print axioms additivity
end TaggedSplit
