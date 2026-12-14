import RationalReciprocal
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}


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
  

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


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

def size (x : Value) := if 0<x.v then x.v else if 0< -x.v then -x.v else 1
theorem sized (x : Value) : 0<size x ∧ Box (size x) x := by
  have r : 0<size x ∧ -(size x)≤x.v ∧ x.v≤size x := by
    unfold size
    by_cases h : 0<x.v
    · rw [if_pos h]
      have q := negOrder (weak h)
      rw [Int.neg_zero] at q
      exact ⟨h,tri q (weak h),refl _⟩
    rw [if_neg h]
    by_cases g : 0< -x.v
    · rw [if_pos g,Int.neg_neg];exact ⟨g,refl _,tri (order h) (weak g)⟩
    rw [if_neg g]
    have q := negOrder (order g)
    rw [Int.neg_zero,Int.neg_neg] at q
    exact ⟨positive 0,tri (show (-1:Int)≤0 by decide) q,tri (order h) (weak (positive 0))⟩
  have d := scale r.1 (show 1≤x.d from x.pos)
  rw [timesComm _ 1,Int.one_mul] at d
  exact ⟨r.1,box.mpr ⟨tri (negOrder d) r.2.1,tri r.2.2 d⟩⟩

theorem both (p : 0<m) (q : 0<n) : 0<m+n ∧ m≤m+n ∧ n≤m+n := by
  have s := orderJoin (refl m) (weak q)
  rw [Int.add_zero] at s
  have t := orderJoin (weak p) (refl n)
  rw [comm 0,Int.add_zero] at t
  exact ⟨tri p s,s,t⟩

theorem clip (hk : 0<k) (e : k≤m) (g : Near m x y) : Near k x y := by
  have t {a b : Value} (r : Sep k a b) : Sep m a b :=
    tri r (rightScale ((gap _ _).mp (RelationalTail.pos hk r)) e)
  exact ⟨fun r => g.1 (t r),fun r => g.2 (t r)⟩

theorem grow (l : n≤m) (p : Box n x) : Box m x :=
  box.mpr ⟨tri (negOrder (rightScale x.pos l)) (box.mp p).1,tri (box.mp p).2 (rightScale x.pos l)⟩

inductive Form where
  | input
  | const (c : Value)
  | sum (u v : Form)
  | prod (u v : Form)
  | recip (n : Int) (u : Form)

def eval : Form → Value → Value
  | .input, x => x
  | .const c, _ => c
  | .sum f g, x => add (eval f x) (eval g x)
  | .prod f g, x => mul (eval f x) (eval g x)
  | .recip _ f, x => inv (eval f x)

def bound (a b : Value) : Form → Int
  | .input => size a + size b
  | .const c => size c
  | .sum f g => bound a b f + bound a b g
  | .prod f g => bound a b f * bound a b g
  | .recip n _ => n

def need (a b : Value) : Form → Int → Int
  | .input, k => k
  | .const _, _ => 1
  | .sum f g, k => need a b f (2*k) + need a b g (2*k)
  | .prod f g, k =>
    let t := (2*k)*(bound a b f + bound a b g)
    need a b f t + need a b g t
  | .recip n f, k => need a b f (k*(n*n))

def Safe (a b : Value) : Form → Prop
  | .input => True
  | .const _ => True
  | .sum f g | .prod f g => Safe a b f ∧ Safe a b g
  | .recip n f => Safe a b f ∧ 0<n ∧ ∀ x, In a b x → Away n (eval f x)

variable {f g : Form}

theorem bounded (h : Safe a b f) :
    0<bound a b f ∧ ∀ x, In a b x → Box (bound a b f) (eval f x) := by
  induction f with
  | input =>
    obtain ⟨p,l,r⟩ := both (sized a).1 (sized b).1
    exact ⟨p,fun x v => ⟨trans (grow l (sized a).2).1 v.1,
      trans v.2 (grow r (sized b).2).2⟩⟩
  | const c => exact ⟨(sized c).1,fun _ _ => (sized c).2⟩
  | sum f g i j =>
    obtain ⟨p,l⟩ := i h.1
    obtain ⟨q,r⟩ := j h.2
    exact ⟨(both p q).1,fun x v => PlaneTaylor.boxAdd (l x v) (r x v)⟩
  | prod f g i j =>
    obtain ⟨p,l⟩ := i h.1
    obtain ⟨q,r⟩ := j h.2
    exact ⟨mulPos p q,fun x v => PlaneTaylor.boxMul p q (l x v) (r x v)⟩
  | recip n f _ => exact ⟨h.2.1,fun x v => inv_box h.2.1 (h.2.2 x v)⟩

theorem modulus (h : Safe a b f) (hk : 0<k) :
    0<need a b f k ∧ ∀ x y, In a b x → In a b y →
      Near (need a b f k) x y → Near k (eval f x) (eval f y) := by
  induction f generalizing k with
  | input => exact ⟨hk,fun _ _ _ _ e => e⟩
  | const c => exact ⟨positive 0,fun _ _ _ _ _ => PlaneTaylor.self hk c⟩
  | sum f g i j =>
    have q := mulPos (positive 1) hk
    obtain ⟨il,l⟩ := i h.1 q
    obtain ⟨ir,r⟩ := j h.2 q
    obtain ⟨p,s,t⟩ := both il ir
    refine ⟨p,?_⟩
    intro x y u v e
    have a := l _ _ u v (clip il s e)
    have b := r _ _ u v (clip ir t e)
    exact plus a b
  | prod f g i j =>
    obtain ⟨m,p⟩ := bounded h.1
    obtain ⟨n,q⟩ := bounded h.2
    obtain ⟨b',ml,nr⟩ := both m n
    have t := mulPos (mulPos (positive 1) hk) b'
    obtain ⟨il,l⟩ := i h.1 t
    obtain ⟨ir,r⟩ := j h.2 t
    obtain ⟨o,s,w⟩ := both il ir
    exact ⟨o,fun x y u v e => PoleFixture.prodNear hk (grow nr (q x u)) (grow ml (p y v))
      (l _ _ u v (clip il s e)) (r _ _ u v (clip ir w e))⟩
  | recip n f i =>
    have p := h.2.1
    obtain ⟨q,r⟩ := i h.1 (mulPos hk (mulPos p p))
    exact ⟨q,fun x y u v e => inv_near p (h.2.2 _ u) (h.2.2 _ v) (r _ _ u v e)⟩

#print axioms sized
#print axioms bounded
#print axioms modulus
end RationalProgram
