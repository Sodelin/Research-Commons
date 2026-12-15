import LocalBracketRoot1915
set_option autoImplicit false
namespace SignedBisection
open ModulusZone (Value)
open RelationalTail (Sep mid)
open MovingWindow (Near atom)
open NamedGraph (Agree image constant)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open BracketRootInterface (Packet Name)

private theorem tr {x y z : Value} (p : le x y) (q : le y z) : le x z := by
  have f := scale z.pos p
  have g := scale x.pos q
  apply unscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem halves {x y : Value} (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

/-- On an exact zero midpoint, retain the left half with zero as right endpoint.
This preserves the binary-branch invariant without a special terminal case. -/
def step (f : Value → Value) (a b : Value) : Value × Value :=
  if (f (mid a b)).v < 0 then (mid a b,b) else (a,mid a b)

def walk (f : Value → Value) (a b : Value) : Nat → Value × Value
  | 0 => (a,b)
  | n+1 => let p := walk f a b n; step f p.1 p.2

def lo (f : Value → Value) (a b : Value) (n : Nat) := (walk f a b n).1
def hi (f : Value → Value) (a b : Value) (n : Nat) := (walk f a b n).2

theorem branch (f : Value → Value) (a b : Value) :
    GaugeBar.Branch a b (lo f a b) (hi f a b) := by
  refine ⟨rfl,rfl,fun i=>?_⟩
  unfold GaugeBar.Child
  simp only [lo,hi,walk,step]
  split
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

theorem order (f : Value → Value) {a b : Value} (H : le a b) :
    ∀ n, le (lo f a b n) (hi f a b n) := by
  intro n
  induction n with
  | zero => exact H
  | succ n ih =>
    rcases (branch f a b).2.2 n with ⟨L,R⟩|⟨L,R⟩ <;> rw [L,R]
    · exact (halves ih).1
    · exact (halves ih).2

theorem nest (f : Value → Value) {a b : Value} (H : le a b) {i j : Nat} (I : i≤j) :
    le (lo f a b i) (lo f a b j) ∧ le (hi f a b j) (hi f a b i) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero I]; exact ⟨refl _,refl _⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le I with E|P
    · rw [E]; exact ⟨refl _,refl _⟩
    obtain ⟨A,D⟩ := ih (Nat.le_of_lt_succ P)
    obtain ⟨L,R⟩ := halves (order f H j)
    rcases (branch f a b).2.2 j with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
    · exact ⟨A,tr R D⟩
    · exact ⟨tr A L,D⟩

theorem signs (f : Value → Value) {a b : Value} (L : (f a).v≤0) (R : 0≤(f b).v) :
    ∀ n, (f (lo f a b n)).v ≤ 0 ∧ 0 ≤ (f (hi f a b n)).v := by
  intro n
  induction n with
  | zero => exact ⟨L,R⟩
  | succ n ih =>
    simp only [lo,hi,walk,step] at ih ⊢
    split
    next p => exact ⟨weak p,ih.2⟩
    next p => exact ⟨ih.1,SignedOrderCore.order p⟩

def packet (f : Value → Value) {a b : Value} (H : le a b)
    (L : (f a).v≤0) (R : 0≤(f b).v) : Packet f where
  lo := lo f a b
  hi := hi f a b
  ordered := order f H
  nested := fun _ _ I => nest f H I
  narrows := fun k _ => GaugeBar.narrow (branch f a b) k
  flank := signs f L R

theorem program {f : RationalProgram.Form} {a b : Value} (H : le a b)
    (L : (RationalProgram.eval f a).v≤0) (R : 0≤(RationalProgram.eval f b).v)
    (safe : RationalProgram.Safe a b f) :
    CutShape.IsCut (Name (packet _ H L R)) ∧
      Agree (image (fun x y=> y=RationalProgram.eval f x) (Name (packet _ H L R))) (constant (atom 0)) :=
  LocalBracketRoot.program_root (packet _ H L R) safe

#print axioms branch
#print axioms packet
#print axioms program
end SignedBisection
