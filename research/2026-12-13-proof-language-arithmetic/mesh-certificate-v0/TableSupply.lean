import DensityGraph
import PairArithmetic
import SignedOrderCore
set_option autoImplicit false
namespace TableSupply
open ModulusZone CoordinateStocks PairArithmetic SignedOrderCore

def product (d : Nat → Int) : Nat → Int
  | 0 => 1
  | n+1 => product d n*d n

def complement (d : Nat → Int) (i : Nat) : Nat → Int
  | 0 => 1
  | n+1 => if i=n then complement d i n else complement d i n*d n

theorem product_pos (d : Nat → Int) (n : Nat) (pos : ∀ i, 0<d i) :
    0<product d n := by
  induction n with
  | zero => change (0:Int)<1; decide
  | succ n ih => exact mulPos ih (pos n)

private theorem outside (d : Nat → Int) (i n : Nat) (h : n≤i) :
    complement d i n=product d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ne : i≠n := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)
    rw [complement,if_neg ne,ih (Nat.le_trans (Nat.le_succ _) h)]
    rfl

-- The common denominator is a product; recovering each numerator
-- uses multiplication by the other factors, not division.
theorem factor (d : Nat → Int) (i n : Nat) (hi : i<n) :
    d i*complement d i n=product d n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    by_cases h : i=n
    · subst i
      rw [complement,if_pos rfl,outside d n n (Nat.le_refl _),product,PairArithmetic.timesComm]
    · rw [complement,if_neg h,←slide,
          ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h)]
      rfl

def tagPoint (p : Native) (tag : Nat → Int) (i : Nat) : Value :=
  ⟨tag i,p.stock,p.stockPos⟩

-- Supplies the ordinate stock and exact tag numerators on any admitted
-- grid. No library rational quotient or choice operator is used.
def from_readings {G : Value → Value → Prop}
    (p : Native) (tag : Nat → Int) (h : Int) (xs : Nat → Value)
    (inside : ∀ i, i<p.last → p.node i≤tag i ∧ tag i≤p.node (i+1))
    (mesh : ∀ i, i<p.last → p.node (i+1)-p.node i≤h)
    (valid : ∀ i, i<p.last → G (tagPoint p tag i) (xs i))
    (respect : ∀ x y z, G x y → y.v*z.d=z.v*y.d → G x z) :
    ArbitraryTag.Table G p := by
  let d := fun i => (xs i).d
  let S := product d p.last
  have pos : 0<S := product_pos d p.last (fun i => (xs i).pos)
  refine ⟨S,pos,h,tag,fun i => (xs i).v*complement d i p.last,inside,mesh,?_⟩
  intro i hi
  apply respect _ (xs i) _ (valid i hi)
  change (xs i).v*S=(xs i).v*complement d i p.last*d i
  rw [slide,PairArithmetic.timesComm (complement d i p.last),factor d i p.last hi]

private theorem finite_readings (ok : Nat → Value → Prop) (n : Nat)
    (h : ∀ i, i<n → ∃ v, ok i v) :
    ∃ ys : Nat → Value, ∀ i, i<n → ok i (ys i) := by
  induction n with
  | zero => exact ⟨fun _ => ⟨0,1,by decide⟩, fun _ k => False.elim (Nat.not_lt_zero _ k)⟩
  | succ n ih =>
    obtain ⟨ys,ys_ok⟩ := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _)))
    obtain ⟨v,hv⟩ := h n (Nat.lt_succ_self _)
    refine ⟨fun i => if i=n then v else ys i,?_⟩
    intro i hi
    change ok i (if i=n then v else ys i)
    by_cases e : i=n
    · subst i
      rw [if_pos rfl]
      exact hv
    · rw [if_neg e]
      exact ys_ok i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e)

-- Neither a global density function nor a chosen sampler is an input.
-- Propositional existence of local readings suffices for a finite table.
theorem exists_table {G : Value → Value → Prop}
    (p : Native) (tag : Nat → Int) (h : Int)
    (inside : ∀ i, i<p.last → p.node i≤tag i ∧ tag i≤p.node (i+1))
    (mesh : ∀ i, i<p.last → p.node (i+1)-p.node i≤h)
    (valid : ∀ i, i<p.last → ∃ v, G (tagPoint p tag i) v)
    (respect : ∀ x y z, G x y → y.v*z.d=z.v*y.d → G x z) :
    Nonempty (ArbitraryTag.Table G p) := by
  obtain ⟨ys, ok⟩ := finite_readings (fun i v => G (tagPoint p tag i) v) p.last valid
  exact ⟨from_readings p tag h ys inside mesh ok respect⟩

theorem one_value {G : Value → Value → Prop} {M : Int}
    (rate : ArbitraryTag.Lip G M) {x y u v : Value}
    (hx : G x u) (hy : G y v) (same : x.v*y.d=y.v*x.d) :
    u.v*v.d=v.v*u.d := by
  have bound {x y u v : Value} (hu : G x u) (hv : G y v) (eq : x.v*y.d=y.v*x.d) :
      u.v*v.d ≤ v.v*u.d := by
    have zero : x.v*y.d-y.v*x.d=0 := by rw [eq,diag]
    have q := rate x y u v hu hv 0 (by rw [zero,Int.neg_zero];exact refl 0)
      (by rw [zero];exact refl 0)
    rw [Int.mul_zero,Int.mul_zero] at q
    have l := unscale (mulPos x.pos y.pos)
      (show x.d*y.d*(u.v*v.d-v.v*u.d) ≤ x.d*y.d*0 by rw [Int.mul_zero];exact q)
    have r := orderJoin l (refl (v.v*u.d))
    rw [Int.sub_eq_add_neg,asc,comm (-(_*_)),inverse,Int.add_zero,comm (0:Int),Int.add_zero] at r
    exact r
  exact anti (bound hx hy same) (bound hy hx same.symm)

private theorem castLe {a b : Nat} (h : a≤b) : Int.ofNat a ≤ Int.ofNat b := by
  have p : Int.ofNat a + Int.ofNat (b-a) = Int.ofNat b := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat b - Int.ofNat a)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem castPos {n : Nat} (hn : 0<n) : 0<Int.ofNat n :=
  castLe (show 1≤n from hn)

def unitGrid (n : Nat) (hn : 0<n) : Native :=
  ⟨Int.ofNat n,castPos hn,n,Int.ofNat,
    fun i _ => castLe (Nat.le_succ i)⟩

-- Arbitrarily fine actual grids without naming a global sampling
-- function. The finite sample witnesses can differ at each precision.
theorem exists_unit_table {G : Value → Value → Prop} (n : Nat) (hn : 0<n)
    (supply : ∀ x : Value, 0≤x.v → x.v≤x.d → ∃ y, G x y)
    (respect : ∀ x y z, G x y → y.v*z.d=z.v*y.d → G x z) :
    ∃ t : ArbitraryTag.Table G (unitGrid n hn), t.h=1 := by
  let p := unitGrid n hn
  let tag := fun i : Nat => Int.ofNat i
  have valid (i : Nat) (hi : i<p.last) : ∃ y, G (tagPoint p tag i) y := by
    apply supply
    · exact castLe (Nat.zero_le i)
    · exact castLe (Nat.le_of_lt hi)
  obtain ⟨ys,ok⟩ := finite_readings (fun i v => G (tagPoint p tag i) v) p.last valid
  have ins : ∀ i, i<p.last → p.node i≤tag i ∧ tag i≤p.node (i+1) :=
    fun i _ => ⟨refl _, castLe (Nat.le_succ i)⟩
  have widths : ∀ i, i<p.last → p.node (i+1)-p.node i≤1 := by
    intro i hi
    change Int.ofNat (i+1)-Int.ofNat i≤1
    have e : Int.ofNat (i+1)=Int.ofNat i+1 := rfl
    rw [e]
    have z : Int.ofNat i+1-Int.ofNat i=1 := by
      rw [PairArithmetic.comm (Int.ofNat i),Int.sub_eq_add_neg,PairArithmetic.asc,
          PairArithmetic.inverse,Int.add_zero]
    rw [z]
    exact refl _
  exact ⟨from_readings p tag 1 ys ins widths ok respect,rfl⟩

#print axioms exists_unit_table
#print axioms unitGrid
#print axioms outside
#print axioms finite_readings
#print axioms exists_table
#print axioms one_value
#print axioms product_pos
#print axioms factor
#print axioms from_readings
end TableSupply
