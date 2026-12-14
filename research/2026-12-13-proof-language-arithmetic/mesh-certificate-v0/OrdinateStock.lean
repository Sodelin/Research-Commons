import Init
import PairArithmetic
set_option autoImplicit false
namespace OrdinateStock

-- A quotient-free checking condition; the constructor below uses
-- Euclidean division on an integer stock. Negative N is permitted.
def FloorBand (N D Q k : Int) : Prop :=
  D*k≤N*Q ∧ N*Q<D*(k+1)

def tick (N D Q : Int) : Int := (N*Q)/D

open PairArithmetic

private theorem oneRep {x : Int} (h : 0<x) : ∃ k : Nat, x = Int.ofNat (k+1) := by
  obtain ⟨n,p⟩ := Int.le.dest_sub (show (1:Int) ≤ x from h)
  refine ⟨n,?_⟩
  have q := congrArg (fun a : Int => a+1) p
  dsimp only at q
  rw [Int.sub_eq_add_neg,asc,comm (-1),inverse,Int.add_zero] at q
  exact q

theorem tri {a b c : Int} (p : a≤b) (q : b≤c) : a≤c := by
  obtain ⟨k,h⟩ := Int.le.dest_sub p
  obtain ⟨l,g⟩ := Int.le.dest_sub q
  change Int.NonNeg (c-a)
  rw [←close a b c,h,g]
  exact Int.NonNeg.mk (k+l)

private theorem timesNeg (x y : Int) : x*(-y) = -(x*y) := by
  have h : x*y+x*(-y)=0 := by rw [←distribute,inverse,Int.mul_zero]
  calc
    _ = x*(-y)+0 := (Int.add_zero _).symm
    _ = x*(-y)+(x*y+ -(x*y)) := by rw [inverse]
    _ = -(x*y) := by rw [←asc,comm _ (x*y),h,comm 0,Int.add_zero]

private theorem timesSub (x y z : Int) : x*(y-z) = x*y-x*z := by
  rw [Int.sub_eq_add_neg,distribute,timesNeg];rfl

private theorem slide (x y z : Int) : x*y*z=x*(y*z) := by
  cases x with
  | ofNat k => exact (natTimes k _ _).symm
  | negSucc k =>
    rw [Int.negSucc_eq, timesComm _ y,timesNeg,timesComm _ z,timesNeg,
        timesComm _ (y*z),timesNeg,timesComm y (↑k+1),
        timesComm z, timesComm (y*z)]
    exact congrArg Neg.neg (natTimes (k+1) y z).symm

private theorem scale {x a b : Int} (hp : 0<x) (p : a≤b) : x*a≤x*b := by
  obtain ⟨k,rfl⟩ := oneRep hp
  obtain ⟨n,q⟩ := Int.le.dest_sub p
  change Int.NonNeg (Int.ofNat (k+1)*b-Int.ofNat (k+1)*a)
  rw [←timesSub,q]
  exact Int.NonNeg.mk ((k+1)*n)

private theorem reflectNonneg {x a : Int} (hp : 0<x) (p : Int.NonNeg (x*a)) :
    Int.NonNeg a := by
  obtain ⟨k,rfl⟩ := oneRep hp
  cases a with
  | ofNat n => exact Int.NonNeg.mk _
  | negSucc m =>
    change Int.NonNeg (Int.negOfNat ((k+1)*(m+1))) at p
    rw [Nat.mul_succ] at p
    change Int.NonNeg (Int.negSucc ((k+1)*m+k)) at p
    cases p

private theorem unscale {x a b : Int} (hp : 0<x) (p : x*a≤x*b) : a≤b := by
  apply reflectNonneg hp
  rw [timesSub]
  exact p

private theorem switch (a b c : Int) : a*(b*c)=b*(a*c) := by
  rw [←slide,timesComm a b,slide]

private theorem rightScale {x a b : Int} (hp : 0<x) (p : a≤b) : a*x≤b*x := by
  rw [timesComm _ x,timesComm _ x]
  exact scale hp p

private theorem subTimes (x y z : Int) : (x-y)*z=x*z-y*z := by
  rw [timesComm,timesSub,timesComm z x,timesComm z y]

private theorem gap (x y : Int) : (x < y) ↔ (0 < y-x) := by
  change Int.NonNeg (y-(x+1)) ↔ Int.NonNeg (y-x-1)
  rw [Int.sub_eq_add_neg,flipSum,←asc]
  exact Iff.rfl

private theorem positive (n : Nat) : (0:Int)<Int.ofNat (n+1) := by
  change Int.NonNeg ((Int.ofNat n+1)-1)
  rw [comm (Int.ofNat n),Int.sub_eq_add_neg,asc, comm (Int.ofNat n), ←asc, inverse,comm 0, Int.add_zero]
  exact Int.NonNeg.mk _

private theorem mulPos {x y : Int} (p : 0<x) (q : 0<y) : 0<x*y := by
  obtain ⟨k,rfl⟩ := oneRep p
  obtain ⟨l,rfl⟩ := oneRep q
  change 0<Int.ofNat ((k+1)*(l+1))
  rw [Nat.mul_succ]
  exact positive _

private theorem reflectPos {x a : Int} (p : 0<x) (q : 0<x*a) : 0<a := by
  obtain ⟨k,h⟩ := oneRep q
  have h0 : Int.NonNeg (x*a) := h.symm ▸ Int.NonNeg.mk _
  cases reflectNonneg p h0 with
  | mk n =>
    cases n with
    | zero =>
      change x*0 = _ at h
      rw [Int.mul_zero] at h
      cases h
    | succ n => exact positive n

private theorem ltScale {x a b : Int} (p : 0<x) (q : a<b) : x*a<x*b := by
  apply (gap _ _).mpr
  rw [←timesSub]
  exact mulPos p ((gap _ _).mp q)

private theorem ltUnscale {x a b : Int} (p : 0<x) (q : x*a<x*b) : a<b := by
  have r := (gap _ _).mp q
  rw [←timesSub] at r
  exact (gap _ _).mpr (reflectPos p r)

private theorem weakStrict {a b c : Int} (p : a≤b) (q : b<c) : a<c :=
  tri (orderJoin p (show (1:Int)≤1 from Int.NonNeg.mk 0)) q


-- The actual Lean quotient, bounded directly on the recursive fuel.
private theorem goBand (d : Nat) (hd : 0<d) (f n : Nat) (h : n<f) :
    d*Nat.div.go d hd f n h ≤ n ∧ n < d*(Nat.div.go d hd f n h + 1) := by
  induction f generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    rw [Nat.div.go.eq_2]
    split
    next p =>
      have hn : n-d<f := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hd p) hd) (Nat.le_of_lt_succ h)
      have a := Nat.add_le_add_left (ih (n-d) hn).1 d
      have b := Nat.add_lt_add_left (ih (n-d) hn).2 d
      rw [cut p, Nat.add_comm d,←Nat.mul_succ] at a b
      exact ⟨a,b⟩
    next p =>
      rw [Nat.mul_zero,Nat.mul_one]
      exact ⟨Nat.zero_le _,Nat.lt_of_not_le p⟩

theorem natBand (n d : Nat) (hd : 0<d) :
    d*(n/d) ≤ n ∧ n < d*(n/d+1) := by
  change d*(Nat.div n d) ≤ n ∧ n < d*(Nat.div n d+1)
  rw [Nat.div.eq_def, dif_pos hd]
  exact goBand d hd (n+1) n (Nat.lt_succ_self _)

private theorem castLe {a b : Nat} (h : a≤b) : Int.ofNat a ≤ Int.ofNat b := by
  have p : Int.ofNat a + Int.ofNat (b-a) = Int.ofNat b := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat b - Int.ofNat a)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem signedBand (x d : Int) (hd : 0<d) :
    d*(x/d) ≤ x ∧ x < d*(x/d+1) := by
  obtain ⟨k,rfl⟩ := oneRep hd
  cases x with
  | ofNat n =>
    obtain ⟨a,b⟩ := natBand n (k+1) (Nat.zero_lt_succ _)
    exact ⟨castLe a,castLe b⟩
  | negSucc n =>
    obtain ⟨a,b⟩ := natBand n (k+1) (Nat.zero_lt_succ _)
    have l := negOrder (castLe b)
    have u := negOrder (castLe a)
    let q := n/(k+1)
    change Int.ofNat (k+1) * (-(Int.ofNat (q+1))) ≤ -(Int.ofNat (n+1)) ∧
      -(Int.ofNat (n+1))+1 ≤ Int.ofNat (k+1)* (-(Int.ofNat (q+1))+1)
    have s (m : Nat) : -Int.ofNat (m+1)+1 = -Int.ofNat m := by
      change -(Int.ofNat m + 1)+1=_
      rw [flipSum,asc,comm (-1),inverse,Int.add_zero]
    rw [s,s,timesNeg,timesNeg]
    exact ⟨l,u⟩

#print axioms natBand
#print axioms signedBand

theorem packet (N D Q : Int) (hD : 0<D) : FloorBand N D Q (tick N D Q) := by
  exact signedBand (N*Q) D hD

-- Directed half-open bands compare without fixing representatives.
theorem directed {N D M E Q k j : Int}
    (hD : 0<D) (hE : 0<E) (hQ : 0<Q) (value : N*E≤M*D)
    (a : FloorBand N D Q k) (b : FloorBand M E Q j) : k≤j := by
  have x := rightScale hE a.1
  have y := rightScale hQ value
  have z := ltScale hD b.2
  rw [slide, timesComm k E, ←slide, slide N, timesComm Q E, ←slide N] at x
  rw [slide M, switch M] at y
  rw [←slide D E] at z
  have t := ltUnscale (mulPos hD hE) (weakStrict (tri x y) z)
  change Int.NonNeg ((j+1)-(k+1)) at t
  rw [←subJoin,diag,Int.add_zero] at t
  exact t

private theorem self (x : Int) : x≤x :=
  Eq.mpr (congrArg Int.NonNeg (diag x)) (Int.NonNeg.mk 0)

private theorem anti {x y : Int} (p : x≤y) (q : y≤x) : x=y := by
  obtain ⟨k,a⟩ := Int.le.dest_sub p
  obtain ⟨l,b⟩ := Int.le.dest_sub q
  have c := close x y x
  rw [a,b,diag] at c
  have d : k+l=0 := Int.ofNat.inj c
  have f : k=0 := Nat.eq_zero_of_le_zero (d ▸ (Nat.le_add_right k l))
  rw [f] at a
  have g := congrArg (fun t : Int => t+x) a
  dsimp only at g
  rw [Int.sub_eq_add_neg,asc,comm (-x),inverse,Int.add_zero,comm (↑(0:Nat))] at g
  change y=x+0 at g
  rw [Int.add_zero] at g
  exact g.symm

theorem same {N D M E Q k j : Int}
    (hD : 0<D) (hE : 0<E) (hQ : 0<Q) (value : N*E=M*D)
    (a : FloorBand N D Q k) (b : FloorBand M E Q j) : k=j :=
  anti (directed hD hE hQ (by rw [value]; exact self _) a b)
    (directed hE hD hQ (by rw [value]; exact self _) b a)

theorem ticks_independent {N D M E Q : Int}
    (hD : 0<D) (hE : 0<E) (hQ : 0<Q) (value : N*E=M*D) :
    tick N D Q=tick M E Q :=
  same hD hE hQ value (packet N D Q hD) (packet M E Q hE)

theorem negative_regression : tick (-1) 2 1 = -1 := rfl

#print axioms same
#print axioms packet
#print axioms directed
#print axioms ticks_independent
#print axioms negative_regression
end OrdinateStock
