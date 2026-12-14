import RootTick
set_option autoImplicit false
namespace SupportTick
open RootTick

-- Integer-coordinate endpoints divided by d. Nontrivial edges only.
structure Edge where
  x : Int
  y : Int
  u : Int
  v : Int
  nz : 0 < (u-x)*(u-x)+(v-y)*(v-y)

def Edge.N (p : Edge) := (p.u-p.x)*(p.u-p.x)+(p.v-p.y)*(p.v-p.y)
def Edge.A (p : Edge) := p.x*p.v-p.y*p.u

-- w^2 = N/d^2 and signed support squared = A^2/(N*d^2).
structure Ticket (p : Edge) (d q r : Int) where
  k : Int
  j : Int
  len : Band p.N (d*d) q k
  height : Band (p.A*p.A) (p.N*(d*d)) r j

def issue (p : Edge) (d q r : Int) (hd : 0<d) (hq : 0<q) (hr : 0<r) : Ticket p d q r :=
  let k := supply p.N (d*d) q (Int.le_of_lt p.nz) (Int.mul_pos hd hd) hq
  let j := supply (p.A*p.A) (p.N*(d*d)) r (nonneg p.A) (Int.mul_pos p.nz (Int.mul_pos hd hd)) hr
  ⟨k.val,j.val,k.property,j.property⟩

variable {p : Edge} {d q r : Int}
def Ticket.low (t : Ticket p d q r) :=
  if 0≤p.A then t.k*t.j else -((t.k+1)*(t.j+1))
def Ticket.width (t : Ticket p d q r) := t.k+t.j+1

theorem recover {x y : Int} (h : 0≤y) (z : x*x≤y*y) : x≤y := by
  apply Int.le_of_not_gt
  intro g
  have := Int.mul_self_lt_mul_self h g
  omega

theorem magnitude (t : Ticket p d q r) (hq : 0<q) (hr : 0<r) :
    d*d*(t.k*t.j) ≤ (p.A.natAbs:Int)*(q*r) ∧
    (p.A.natAbs:Int)*(q*r) ≤ d*d*((t.k+1)*(t.j+1)) := by
  obtain ⟨l,a,b⟩ := t.len
  obtain ⟨s,c,e⟩ := t.height
  have low := Int.mul_le_mul a c
    (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt p.nz) (nonneg d)) (nonneg _))
    (Int.mul_nonneg (Int.le_of_lt p.nz) (nonneg _))
  have high := Int.mul_le_mul (Int.le_of_lt b) (Int.le_of_lt e)
    (Int.mul_nonneg (nonneg _) (nonneg _)) (Int.mul_nonneg (nonneg _) (nonneg _))
  have eq : (p.A.natAbs:Int)*(p.A.natAbs:Int)=p.A*p.A := by
    rw [←Int.natCast_mul,Int.natAbs_mul_self]
  have sq : ((p.A.natAbs:Int)*(q*r))*((p.A.natAbs:Int)*(q*r))=p.A*p.A*(q*r*(q*r)) := by
    rw [←eq]; simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  constructor
  · apply recover (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.le_of_lt (Int.mul_pos hq hr)))
    rw [sq]
    apply Int.le_of_mul_le_mul_left _ (show 0<p.N from p.nz)
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using low
  · apply recover (Int.mul_nonneg (nonneg _) (Int.mul_nonneg (by omega) (by omega)))
    rw [sq]
    apply Int.le_of_mul_le_mul_left _ (show 0<p.N from p.nz)
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using high

theorem signed (t : Ticket p d q r) (hq : 0<q) (hr : 0<r) :
    d*d*t.low ≤ p.A*(q*r) ∧ p.A*(q*r) ≤ d*d*(t.low+t.width) := by
  obtain ⟨l,h⟩ := magnitude t hq hr
  unfold Ticket.low Ticket.width
  cases (inferInstance : Decidable (0≤p.A)) with
  | isTrue a =>
    rw [if_pos a]
    rw [Int.natAbs_of_nonneg a] at l h
    rw [show t.k*t.j+(t.k+t.j+1)=(t.k+1)*(t.j+1) by
      simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]; omega]
    exact ⟨l,h⟩
  | isFalse a =>
    rw [if_neg a]
    have z : (p.A.natAbs:Int) = -p.A := by
      rw [←Int.natAbs_neg,Int.natAbs_of_nonneg (by omega)]
    rw [z,Int.neg_mul] at l h
    rw [show -((t.k+1)*(t.j+1))+(t.k+t.j+1)= -(t.k*t.j) by
      simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]; omega,
      Int.mul_neg,Int.mul_neg]
    constructor <;> omega

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum f n + f n

-- Independent stocks q,r. No exact length or support values supplied.
theorem accumulate (P : Nat → Edge) (n : Nat) (hd : 0<d) (hq : 0<q) (hr : 0<r) :
    let t := fun i => issue (P i) d q r hd hq hr
    let L := sum (fun i => (t i).low) n
    let W := sum (fun i => (t i).width) n
    let A := sum (fun i => (P i).A) n
    d*d*L ≤ A*(q*r) ∧ A*(q*r) ≤ d*d*(L+W) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have w := signed (issue (P n) d q r hd hq hr) hq hr
    dsimp only at ih ⊢
    rw [sum,sum,sum]
    simp only [Int.mul_add,Int.add_mul] at ih w ⊢
    constructor <;> omega

-- At equal stock q, the total width divided by q^2 is bounded
-- by a computable constant (unit-stock widths plus 1 per edge) / q.
theorem decay (P : Nat → Edge) (n : Nat) (hd : 0<d) (hq : 0<q) :
    let t := fun i => issue (P i) d q q hd hq hq
    let base := fun i => issue (P i) d 1 1 hd (by decide) (by decide)
    sum (fun i => (t i).width) n ≤
      sum (fun i => (base i).width + 1) n * q := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    let t := issue (P n) d q q hd hq hq
    let b := issue (P n) d 1 1 hd (by decide) (by decide)
    have l := (overlap (Int.mul_pos hd hd) (Int.mul_pos hd hd) hq (by decide : (0:Int)<1)
      rfl t.len b.len).1
    have h := (overlap (Int.mul_pos (show 0<(P n).N from (P n).nz) (Int.mul_pos hd hd))
      (Int.mul_pos (show 0<(P n).N from (P n).nz) (Int.mul_pos hd hd)) hq (by decide : (0:Int)<1)
      rfl t.height b.height).1
    have step : t.width ≤ (b.width+1)*q := by
      simp only [Ticket.width,Int.mul_one,Int.one_mul,Int.add_mul] at l h ⊢
      omega
    dsimp only at ih ⊢
    rw [sum,sum,Int.add_mul]
    exact Int.add_le_add ih step

#print axioms issue
#print axioms signed
#print axioms accumulate
#print axioms decay
end SupportTick
