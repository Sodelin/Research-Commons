import LedgerGaugeRigidity
set_option autoImplicit false
namespace LedgerGaugeBudget
open ModulusZone (Value)
open AdjacentSplice (Sat)
open CoordinateStocks (Native)
open ArbitraryTag (Table)
open ReverseWindow (Cell Ledger)
open SignedOrderCore PairArithmetic

def offset (Q R : Int) (f g : Nat → Int) (i : Nat) := g i*Q-f i*R

/-- The offset has rational stock QR. Width has physical stock P.
    Both orientations are recorded; no chosen absolute-value operation. -/
def Budget (j P Q R x y w : Int) :=
  j*(P*(y-x))≤w*(2*(Q*R)) ∧ j*(P*(x-y))≤w*(2*(Q*R))

private theorem swap_sub (a b c d : Int) :
    (a-b)-(c-d)=(a-c)-(b-d) := by
  have reverse (x y z : Int) : x-(y-z)=x+(z-y) := by rw [Int.sub_eq_add_neg,diff]
  rw [reverse,reverse,subJoin,subJoin,comm b c]

private theorem adjacent (Q R : Int) (f g : Nat → Int) (i k : Nat) :
    offset Q R f g k-offset Q R f g i=
      (g k-g i)*Q-(f k-f i)*R := by
  unfold offset
  rw [swap_sub,subTimes,subTimes]

theorem cell_budget {P S Q R j w z u v : Int}
    (Spos : 0<S) (q : 0<Q) (r : 0<R)
    (first : Cell P S Q j w z u) (second : Cell P S R j w z v) :
    j*(P*(v*Q-u*R))≤w*(2*(Q*R)) ∧ j*(P*(u*R-v*Q))≤w*(2*(Q*R)) := by
  let C := w*z*(Q*R)
  let F := (u*R)*(P*S)
  let H := (v*Q)*(P*S)
  let B := w*(S*(Q*R))
  have fa : j*(C-F)≤B := by
    have a := rightScale r first.1
    dsimp only [C,F,B]
    simp only [timesSub,subTimes,slide,timesComm,switch] at a ⊢
    exact a
  have fb : j*(F-C)≤B := by
    have a := rightScale r first.2
    dsimp only [C,F,B]
    simp only [timesSub,subTimes,slide,timesComm,switch] at a ⊢
    exact a
  have ha : j*(C-H)≤B := by
    have a := rightScale q second.1
    dsimp only [C,H,B]
    simp only [timesSub,subTimes,slide,timesComm,switch] at a ⊢
    exact a
  have hb : j*(H-C)≤B := by
    have a := rightScale q second.2
    dsimp only [C,H,B]
    simp only [timesSub,subTimes,slide,timesComm,switch] at a ⊢
    exact a
  have one : j*(H-F)≤B+B := by
    have h := orderJoin fa hb
    rw [←distribute,close] at h
    exact h
  have two : j*(F-H)≤B+B := by
    have h := orderJoin ha fb
    rw [←distribute,close] at h
    exact h
  have b : B+B=S*(w*(2*(Q*R))) := by
    dsimp only [B]
    have e (x : Int) : x+x=2*x := by
      change x+x=(1+1)*x
      rw [distributeLeft,Int.one_mul]
    rw [e]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [b] at one two
  constructor
  · apply unscale Spos
    dsimp only [H,F] at one
    simp only [timesSub,subTimes,slide,timesComm,switch] at one ⊢
    exact one
  apply unscale Spos
  dsimp only [H,F] at two
  simp only [timesSub,subTimes,slide,timesComm,switch] at two ⊢
  exact two

private theorem join_budget {j P Q R x y z w h : Int}
    (u : Budget j P Q R x y w) (v : Budget j P Q R y z h) :
    Budget j P Q R x z (w+h) := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  have l := orderJoin a c
  have r := orderJoin d b
  rw [←distribute,←distribute,close,←distributeLeft] at l r
  rw [comm h w] at r
  exact ⟨l,r⟩

/-- Any pair of visited nodes; cumulative width is their coordinate
    difference, regardless of intervening number of cells. -/
theorem segment {G : Value → Value → Prop} {p : Native} {A : Table (Sat G) p}
    {j Q R : Int} {f g : Nat → Int} (q : 0<Q) (r : 0<R)
    (l : Ledger A j Q f) (h : Ledger A j R g) (m n : Nat) (mn : m≤n) (np : n≤p.last) :
    Budget j p.stock Q R (offset Q R f g m) (offset Q R f g n) (p.node n-p.node m) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.eq_zero_of_le_zero mn]
    unfold Budget
    rw [diag,diag,Int.mul_zero,Int.mul_zero,zeroTimes]
    exact ⟨refl _,refl _⟩
  | succ n ih =>
    cases Nat.eq_or_lt_of_le mn with
    | inl e =>
      subst m
      unfold Budget
      rw [diag,diag,Int.mul_zero,Int.mul_zero,zeroTimes]
      exact ⟨refl _,refl _⟩
    | inr e =>
      have k : n<p.last := np
      have prev := ih m (Nat.le_of_lt_succ e) (Nat.le_of_lt k)
      have z : Budget j p.stock Q R (offset Q R f g n) (offset Q R f g (n+1))
          (p.node (n+1)-p.node n) := by
        unfold Budget
        rw [adjacent,adjacent]
        have b := cell_budget A.pos q r (l n k) (h n k)
        -- The reverse orientation is the same difference with both
        -- adjacent changes negated.
        have opp : (g n-g (n+1))*Q-(f n-f (n+1))*R =
            (f (n+1)-f n)*R-(g (n+1)-g n)*Q := by
          rw [←diff (g n) (g (n+1)),←diff (f n) (f (n+1)),
            timesComm (-_),timesNeg,timesComm (-_),timesNeg,
            Int.sub_eq_add_neg,Int.neg_neg,comm (-(Q*(g (n+1)-g n))),←Int.sub_eq_add_neg,
            timesComm Q,timesComm R]
        rw [opp]
        exact b
      have w := join_budget prev z
      rw [close] at w
      exact w

theorem both_sides {G : Value → Value → Prop} {p : Native} {A : Table (Sat G) p}
    {j Q R : Int} {f g : Nat → Int} (q : 0<Q) (r : 0<R)
    (l : Ledger A j Q f) (h : Ledger A j R g)
    (endEq : offset Q R f g p.last=offset Q R f g 0) (i : Nat) (ip : i≤p.last) :
    Budget j p.stock Q R (offset Q R f g 0) (offset Q R f g i) (p.node i-p.node 0) ∧
    Budget j p.stock Q R (offset Q R f g 0) (offset Q R f g i) (p.node p.last-p.node i) := by
  have a := segment q r l h 0 i (Nat.zero_le _) ip
  have b := segment q r l h i p.last ip (Nat.le_refl _)
  rw [endEq] at b
  exact ⟨a,b.2,b.1⟩

namespace Sharp
open LedgerGaugeRigidity.Fixture (grid tags g)

/-- Opposite allowable errors on the two cells, with equal endpoint
    difference. The denominator-2 ledger is the earlier fixture. -/
def opposite (i : Nat) : Int := if i=0 then 0 else 2

theorem attained :
    Ledger tags 1 1 opposite ∧ Ledger tags 1 2 g ∧
    offset 1 2 opposite g 2=offset 1 2 opposite g 0 ∧
    1*(grid.stock*(offset 1 2 opposite g 0-offset 1 2 opposite g 1))=
      (grid.node 1-grid.node 0)*(2*((1:Int)*2)) := by
  refine ⟨?_,LedgerGaugeRigidity.Fixture.shared_endpoint_not_shift.2.1,rfl,rfl⟩
  intro i h
  change i<2 at h
  cases i with
  | zero =>
    change Cell 1 1 1 1 1 1 (opposite 1-opposite 0)
    unfold Cell opposite
    decide
  | succ i =>
    cases i with
    | zero =>
      change Cell 1 1 1 1 1 1 (opposite 2-opposite 1)
      unfold Cell opposite
      decide
    | succ i => exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

#print axioms attained
end Sharp
#print axioms cell_budget
#print axioms segment
#print axioms both_sides
end LedgerGaugeBudget

