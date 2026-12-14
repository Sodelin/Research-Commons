import RationalModulus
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


private theorem reserve (h : 2*x.d≤n*x.v) (e : ¬Sep n y x) : y.d≤n*y.v := by
  apply order
  intro u
  have p := rightScale y.pos h
  have q := rightScale x.pos (weak u)
  rw [slide 2,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul] at p
  have g := orderJoin p (negOrder q)
  rw [timesComm y.d x.d,asc,inverse,Int.add_zero,timesComm x.d y.d,slide n,slide n,
    ←Int.sub_eq_add_neg,←timesSub] at g
  exact e g

def far (n : Int) (x : Value) :=
  decide (2*x.d≤n*x.v ∨ 2*x.d≤n*(-x.v))

theorem protect (h : far n x = true) (g : Near n x y) : Away n y := by
  rcases of_decide_eq_true h with p|p
  · exact .inl (reserve p g.2)
  exact .inr (reserve (x:=OrientedCut.neg x) (y:=OrientedCut.neg y) p
    (mt OrientedCut.reflected.mp g.1))

inductive Tree where
  | leaf
  | split (c : Value) (left right : Tree)

def scan (f : Form) (n m : Int) : Tree → Value → Value → Bool
  | .leaf, a, b =>
     decide (¬a.d*b.d≤m*(b.v*a.d-a.v*b.d)) && far n (eval f a)
  | .split c L R, a, b =>
     decide (a.v*c.d≤c.v*a.d ∧ c.v*b.d≤b.v*c.d) &&
      (scan f n m L a c && scan f n m R c b)

def verify (a b : Value) (s : Tree) : Form → Bool
  | .input | .const _ => true
  | .sum f g | .prod f g => verify a b s f && verify a b s g
  | .recip n f => verify a b s f && (decide (0<n) && scan f n (need a b f n) s a b)

variable {f : Form} {s : Tree}

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have w := scale x.pos q
  apply unscale y.pos
  simp only [slide,switch,timesComm] at v w ⊢
  exact tri v w

private theorem both_true {l r : Bool} (e : (l && r) = true) : l=true ∧ r=true := by
  cases l <;> cases r <;> first | exact ⟨rfl,rfl⟩ | cases e

theorem locate (h : scan f n m s a b = true) (p : 0<m) (g : In a b x) :
    ∃ y, In a b y ∧ far n (eval f y) = true ∧ Near m y x := by
  induction s generalizing a b with
  | leaf =>
    obtain ⟨v,q⟩ := both_true h
    have w : ¬Sep m a b := of_decide_eq_true (p:=¬a.d*b.d≤m*(b.v*a.d-a.v*b.d)) v
    exact ⟨a,⟨refl _,trans g.1 g.2⟩,q,fun r => w (CutMesh.right p g.2 r),
      fun r => noLt g.1 (RelationalTail.pos p r)⟩
  | split c L R i j =>
    obtain ⟨o,q⟩ := both_true h
    obtain ⟨l,r⟩ := both_true q
    have e : le a c ∧ le c b := of_decide_eq_true (p:=a.v*c.d≤c.v*a.d ∧ c.v*b.d≤b.v*c.d) o
    by_cases w : x.v*c.d<c.v*x.d
    · obtain ⟨y,d,t⟩ := i l ⟨g.1,weak w⟩
      exact ⟨y,⟨d.1,trans d.2 e.2⟩,t⟩
    obtain ⟨y,d,t⟩ := j r ⟨order w,g.2⟩
    exact ⟨y,⟨trans e.1 d.1,d.2⟩,t⟩

theorem sound (h : verify a b s f = true) : Safe a b f := by
  induction f with
  | input => exact True.intro
  | const => exact True.intro
  | sum f g i j | prod f g i j =>
    obtain ⟨l,r⟩ := both_true h
    exact ⟨i l,j r⟩
  | recip n f i =>
    obtain ⟨v,w⟩ := both_true h
    obtain ⟨q,t⟩ := both_true w
    have p : 0<n := of_decide_eq_true q
    have g := i v
    obtain ⟨d,e⟩ := modulus g p
    refine ⟨g,p,?_⟩
    intro x u
    obtain ⟨y,l,r,z⟩ := locate t d u
    exact protect r (e _ _ l u z)

#print axioms protect
#print axioms locate
#print axioms sound
end RationalProgram
