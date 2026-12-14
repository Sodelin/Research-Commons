import PrimitiveChord
set_option autoImplicit false
namespace PoleFixture
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open AdjacentSplice (Same same_trans delta)
open EndpointMotion (add)
open WindowSlope (area le)
open RealLinear (mul slope)
open GaugeReplay (carryAdd carryLe)
open OrientedCut (neg)
open RelationalTail (Sep)
open MovingWindow (Near atom)
variable {x y a b z w l u : Value} {k j m C M : Int}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩
  

private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]


private theorem ext {p q : Value} (h : p.v=q.v) (d : p.d=q.d) : p=q := by
  cases p;cases q;dsimp only at h d;cases h;cases d;rfl

private theorem mc (x y : Value) : mul x y=mul y x := ext (timesComm _ _) (timesComm _ _)
private theorem ma (x y z : Value) : mul (mul x y) z=mul x (mul y z) := ext (slide _ _ _) (slide _ _ _)
private theorem ms (x y z : Value) : mul x (mul y z) = mul y (mul x z) :=
  ext (switch _ _ _) (switch _ _ _)

def cubic (x : Value) := mul x (mul x x)
def sumSq (x y : Value) := add (mul x x) (add (mul x y) (mul y y))

theorem cube (x y : Value) : Same (area x y (sumSq x y))
    (add (cubic y) (neg (cubic x))) := by
  have l := slope x y (mul x x)
  have m := slope x y (mul x y)
  have r := slope x y (mul y y)
  rw [ms y x x,mc y x] at l
  rw [ms y x y] at m
  apply same_trans (GaugeLedger.linear _ _ _ _)
  apply same_trans (carryAdd l (same_trans (GaugeLedger.linear _ _ _ _) (carryAdd m r)))
  apply same_trans (carryAdd (a:=add (mul x (mul x y)) (neg (cubic x))) rfl
    (CrossingChord.undo rfl _ _))
  exact CrossingChord.undo rfl _ _

def inv (x : Value) : Value :=
  if h : 0<x.v-x.d then ⟨-x.d,x.v-x.d,h⟩ else atom 0

def Safe (x : Value) := 0<x.v-x.d

theorem inverseSlope (hx : Safe x) (hy : Safe y) :
    Same (area x y (mul (inv x) (inv y))) (add (inv y) (neg (inv x))) := by
  unfold Safe at hx hy
  unfold inv
  rw [dif_pos hx,dif_pos hy]
  dsimp only [Same,area,mul,add,AdjacentSplice.plus,OrientedCut.neg,delta]
  have e : (-y.d)*(x.v-x.d)+ -(-x.d)*(y.v-y.d) = y.v*x.d-x.v*y.d := by
    rw [Int.neg_neg,timesComm (-_),timesNeg,subTimes,timesSub,diff,timesComm x.d y.d,
      timesComm x.d y.v,PairArithmetic.close]
  rw [e,timesComm (-x.d),timesNeg,timesComm (-y.d),timesNeg x.d y.d,Int.neg_neg]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

private theorem weight {f g : Value} (e : Same (area x y z) (add g (neg f))) (w : Value) :
    Same (area x y (mul z w)) (add (mul g w) (neg (mul f w))) := by
  have eq : area x y (mul z w) = mul (area x y z) w := ext (slide _ _ _).symm (slide _ _ _).symm
  rw [eq]
  have p : Same (mul (area x y z) w) (mul (add g (neg f)) w) := by
    dsimp only [Same,mul]
    rw [mix,mix (add g (neg f)).v,show (area x y z).v*(add g (neg f)).d=(add g (neg f)).v*(area x y z).d from e]
  apply same_trans p
  dsimp only [Same,mul,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [timesComm (-f.v),timesNeg,timesComm _ f.v,timesComm (-_),timesNeg]
  apply anti <;> simp only [distribute,distributeLeft,slide,switch,timesComm,timesNeg] <;> exact refl _

def third : Value := ⟨1,3,positive 2⟩
def H (x : Value) := add (mul (cubic x) third) (mul (inv x) (atom 3))
def S (x y : Value) := add (mul (sumSq x y) third) (mul (mul (inv x) (inv y)) (atom 3))

theorem secant (hx : Safe x) (hy : Safe y) :
    Same (area x y (S x y)) (add (H y) (neg (H x))) := by
  apply same_trans (GaugeLedger.linear _ _ _ _)
  apply same_trans (carryAdd (weight (cube x y) third) (weight (inverseSlope hx hy) (atom 3)))
  have n (a b : Value) : add (neg a) (neg b) = neg (add a b) := by
    refine ext ?_ rfl
    dsimp only [add,AdjacentSplice.plus,OrientedCut.neg]
    rw [timesComm (-a.v),timesNeg,timesComm b.d,timesComm (-b.v),timesNeg,timesComm a.d b.v,flipSum]
  rw [exchange,n]
  exact rfl

#print axioms cube
#print axioms inverseSlope
#print axioms secant

def f (x : Value) := add (mul x x) (mul (mul (inv x) (inv x)) (atom 3))

theorem diagS (x : Value) : Same (S x x) (f x) := by
  have tr (u : Value) : Same (mul (add u (add u u)) third) u := by
    dsimp only [Same,add,AdjacentSplice.plus,mul,third]
    have three (a : Int) : a+(a+a)=a*3 := by
      change a+(a+a)=a*(1+(1+1))
      rw [distribute,distribute,timesComm a 1,Int.one_mul]
    rw [timesComm _ 1,Int.one_mul]
    simp only [distributeLeft,slide]
    rw [three]
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  exact carryAdd (tr _) rfl

private theorem plus (e : Near (2*k) x y) (f : Near (2*k) z w) :
    Near k (add x z) (add y w) := by
  have step {a b c d : Value} (s : ¬Sep (2*k) a b) (t : ¬Sep (2*k) c d) :
      ¬Sep k (add a c) (add b d) := by
    intro bad
    rcases RelationalTail.split bad (add b c) with g|g
    · exact s ((shiftSep _ _ _ _).mp g)
    rw [sym b c,sym b d] at g
    exact t ((shiftSep _ _ _ _).mp g)
  exact ⟨step e.1 f.1,step e.2 f.2⟩

private theorem clip (hk : 0<k) (e : k≤m) (g : Near m x y) : Near k x y := by
  have t {a b : Value} (r : Sep k a b) : Sep m a b :=
    tri r (rightScale ((gap _ _).mp (RelationalTail.pos hk r)) e)
  exact ⟨fun r => g.1 (t r),fun r => g.2 (t r)⟩

private theorem joint {j : Int} (hk : 0<k) (hj : 0<j) :
    ∃ m : Int, 0<m ∧ k≤m ∧ j≤m := by
  have u := orderJoin (refl k) (weak hj)
  rw [Int.add_zero] at u
  have v := orderJoin (refl j) (weak hk)
  rw [Int.add_zero,comm j] at v
  exact ⟨_,tri hk u,u,v⟩


def Box (M : Int) (x : Value) := le (atom (-M)) x ∧ le x (atom M)
def In (a b t : Value) := le a t ∧ le t b

def Clear (a b : Value) (C M : Int) := 0<C ∧ 0<M ∧
  ∀ x, In a b x → Safe x ∧ x.d ≤ C*(x.v-x.d) ∧ Box M x

theorem clearance (ab : le a b) (p : Safe a) : Clear a b a.d b.v := by
  have all (x : Value) (t : In a b x) : Safe x ∧ x.d ≤ a.d*(x.v-x.d) := by
    have u := orderJoin t.1 (refl (-(a.d*x.d)))
    rw [←Int.sub_eq_add_neg,←Int.sub_eq_add_neg,←subTimes,timesComm x.v,←timesSub] at u
    have h := rightScale x.pos (show 1≤a.v-a.d from p)
    rw [Int.one_mul] at h
    exact ⟨reflectPos a.pos (tri x.pos (tri h u)),tri h u⟩
  have pb := tri b.pos (weak ((gap _ _).mpr (all b ⟨ab,refl _⟩).1))
  refine ⟨a.pos,pb,?_⟩
  intro x t
  obtain ⟨h,u⟩ := all x t
  have px := tri x.pos (weak ((gap _ _).mpr h))
  have l := negOrder (weak (mulPos pb x.pos))
  rw [Int.neg_zero,timesComm b.v,←timesNeg,timesComm] at l
  have m := scale px (show 1≤b.d from b.pos)
  exact ⟨h,u,tri l (weak (mulPos px (positive 0))),tri m t.2⟩

theorem invBox (e : Clear a b C M) (t : In a b x) : Box C (inv x) := by
  obtain ⟨hx,d,_⟩ := e.2.2 x t
  unfold Safe at hx
  unfold inv
  rw [dif_pos hx]
  dsimp only [Box,le,atom]
  have h := negOrder d
  rw [timesComm C,←timesNeg,timesComm] at h
  rw [timesComm (-x.d),Int.one_mul]
  have v := negOrder (weak x.pos)
  rw [Int.neg_zero] at v
  exact ⟨h,tri v (weak (mulPos e.1 hx))⟩

theorem invNear (e : Clear a b C M) (t : In a b x) (u : In a b y)
    (n : Near (k*(C*C)) x y) : Near k (inv x) (inv y) := by
  have step {x y : Value} (p : In a b x) (q : In a b y)
      (h : Sep k (inv x) (inv y)) : Sep (k*(C*C)) x y := by
    obtain ⟨hx,dx,_⟩ := e.2.2 x p
    obtain ⟨hy,dy,_⟩ := e.2.2 y q
    unfold Safe at hx hy
    unfold inv at h
    rw [dif_pos hx,dif_pos hy] at h
    have eq : (-y.d)*(x.v-x.d)- (-x.d)*(y.v-y.d) = y.v*x.d-x.v*y.d := by
      rw [timesComm (-_),timesNeg,timesComm (-x.d),timesNeg,Int.sub_eq_add_neg (a:=-_),Int.neg_neg,
        subTimes,subTimes,diff,timesComm x.d y.d,PairArithmetic.close]
    dsimp only [RelationalTail.Sep] at h
    rw [eq] at h
    have d := tri (rightScale y.pos dx) (scale (mulPos e.1 hx) dy)
    rw [mix] at d
    have g := tri d (scale (mulPos e.1 e.1) h)
    rw [switch (C*C),←slide] at g
    exact g
  exact ⟨fun h => n.1 (step t u h),fun h => n.2 (step u t h)⟩
#print axioms diagS
#print axioms clearance
#print axioms invBox
#print axioms invNear

theorem prodNear (hk : 0<k) (b : Box M y) (c : Box M z)
    (h : Near ((2*k)*M) x z) (f : Near ((2*k)*M) y w) :
    Near k (mul x y) (mul z w) := by
  have l := RateContinuity.pull (mulPos (positive 1) hk) (slope x z y) b h
  have r := RateContinuity.pull (mulPos (positive 1) hk) (slope y w z) c f
  rw [mc y z,mc w z] at r
  exact ⟨fun d => (RelationalTail.split d (mul z y)).elim l.1 r.1,
    fun d => (RelationalTail.split d (mul z y)).elim r.2 l.2⟩

def UC (a b : Value) (g : Value → Value → Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ x y z w, In a b x → In a b y → In a b z → In a b w →
    Near m x z → Near m y w → Near k (g x y) (g z w)

variable {F G : Value → Value → Value}
theorem ucAdd (f : UC a b F) (g : UC a b G) : UC a b (fun x y => add (F x y) (G x y)) := by
  intro k hk
  obtain ⟨u,p,t⟩ := f _ (mulPos (positive 1) hk)
  obtain ⟨v,q,s⟩ := g _ (mulPos (positive 1) hk)
  obtain ⟨m,h,l,r⟩ := joint p q
  exact ⟨m,h,fun x y z w a b c d f g =>
    plus (t x y z w a b c d (clip p l f) (clip p l g))
      (s x y z w a b c d (clip q r f) (clip q r g))⟩

theorem ucScale (f : UC a b F) (p : 0<M) (h : Box M z) :
    UC a b (fun x y => mul (F x y) z) := by
  intro k hk
  obtain ⟨u,r,t⟩ := f _ (mulPos hk p)
  exact ⟨u,r,fun x y z w a b c d f g => RateContinuity.pull hk (slope _ _ _) h (t x y z w a b c d f g)⟩

theorem uniform (e : Clear a b C M) : UC a b S := by
  have h : UC a b (fun x _ => mul x x) := by
    intro k hk
    exact ⟨_,mulPos (mulPos (positive 1) hk) e.2.1,fun _ _ _ _ u _ w _ l _ =>
      prodNear hk (e.2.2 _ u).2.2 (e.2.2 _ w).2.2 l l⟩
  have g : UC a b (fun x y => mul x y) := by
    intro k hk
    exact ⟨_,mulPos (mulPos (positive 1) hk) e.2.1,fun _ _ _ _ _ v w _ l r =>
      prodNear hk (e.2.2 _ v).2.2 (e.2.2 _ w).2.2 l r⟩
  have u : UC a b (fun _ y => mul y y) := by
    intro k hk
    obtain ⟨_,p,t⟩ := h k hk
    exact ⟨_,p,fun x y z w a b c d l r => t y x w z b a d c r l⟩
  have j : UC a b (fun x y => mul (inv x) (inv y)) := by
    intro k hk
    exact ⟨_,mulPos (mulPos (mulPos (positive 1) hk) e.1) (mulPos e.1 e.1),
      fun _ _ _ _ a b c d l r => prodNear hk (invBox e b) (invBox e c)
        (invNear e a c l) (invNear e b d r)⟩
  exact ucAdd (ucScale (ucAdd h (ucAdd g u)) (positive 0) (show Box 1 third from ⟨by unfold le;decide,by unfold le;decide⟩))
    (ucScale j (positive 2) (show Box 3 (atom 3) from ⟨by unfold le;decide,by unfold le;decide⟩))

#print axioms prodNear
#print axioms ucAdd
#print axioms ucScale
#print axioms uniform
end PoleFixture
