import PairArithmetic
set_option autoImplicit false
namespace SignedOrderCore
open PairArithmetic
theorem oneRep {x : Int} (h : 0<x) : ∃ k : Nat, x = Int.ofNat (k+1) := by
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

theorem timesNeg (x y : Int) : x*(-y) = -(x*y) := by
  have h : x*y+x*(-y)=0 := by rw [←distribute,inverse,Int.mul_zero]
  calc
    _ = x*(-y)+0 := (Int.add_zero _).symm
    _ = x*(-y)+(x*y+ -(x*y)) := by rw [inverse]
    _ = -(x*y) := by rw [←asc,comm _ (x*y),h,comm 0,Int.add_zero]

theorem timesSub (x y z : Int) : x*(y-z) = x*y-x*z := by
  rw [Int.sub_eq_add_neg,distribute,timesNeg];rfl

theorem slide (x y z : Int) : x*y*z=x*(y*z) := by
  cases x with
  | ofNat k => exact (natTimes k _ _).symm
  | negSucc k =>
    rw [Int.negSucc_eq, timesComm _ y,timesNeg,timesComm _ z,timesNeg,
        timesComm _ (y*z),timesNeg,timesComm y (↑k+1),
        timesComm z, timesComm (y*z)]
    exact congrArg Neg.neg (natTimes (k+1) y z).symm

theorem scale {x a b : Int} (hp : 0<x) (p : a≤b) : x*a≤x*b := by
  obtain ⟨k,rfl⟩ := oneRep hp
  obtain ⟨n,q⟩ := Int.le.dest_sub p
  change Int.NonNeg (Int.ofNat (k+1)*b-Int.ofNat (k+1)*a)
  rw [←timesSub,q]
  exact Int.NonNeg.mk ((k+1)*n)

theorem reflectNonneg {x a : Int} (hp : 0<x) (p : Int.NonNeg (x*a)) :
    Int.NonNeg a := by
  obtain ⟨k,rfl⟩ := oneRep hp
  cases a with
  | ofNat n => exact Int.NonNeg.mk _
  | negSucc m =>
    change Int.NonNeg (Int.negOfNat ((k+1)*(m+1))) at p
    rw [Nat.mul_succ] at p
    change Int.NonNeg (Int.negSucc ((k+1)*m+k)) at p
    cases p

theorem unscale {x a b : Int} (hp : 0<x) (p : x*a≤x*b) : a≤b := by
  apply reflectNonneg hp
  rw [timesSub]
  exact p

theorem switch (a b c : Int) : a*(b*c)=b*(a*c) := by
  rw [←slide,timesComm a b,slide]

theorem rightScale {x a b : Int} (hp : 0<x) (p : a≤b) : a*x≤b*x := by
  rw [timesComm _ x,timesComm _ x]
  exact scale hp p

theorem subTimes (x y z : Int) : (x-y)*z=x*z-y*z := by
  rw [timesComm,timesSub,timesComm z x,timesComm z y]

theorem gap (x y : Int) : (x < y) ↔ (0 < y-x) := by
  change Int.NonNeg (y-(x+1)) ↔ Int.NonNeg (y-x-1)
  rw [Int.sub_eq_add_neg,flipSum,←asc]
  exact Iff.rfl

theorem positive (n : Nat) : (0:Int)<Int.ofNat (n+1) := by
  change Int.NonNeg ((Int.ofNat n+1)-1)
  rw [comm (Int.ofNat n),Int.sub_eq_add_neg,asc, comm (Int.ofNat n), ←asc, inverse,comm 0, Int.add_zero]
  exact Int.NonNeg.mk _

theorem mulPos {x y : Int} (p : 0<x) (q : 0<y) : 0<x*y := by
  obtain ⟨k,rfl⟩ := oneRep p
  obtain ⟨l,rfl⟩ := oneRep q
  change 0<Int.ofNat ((k+1)*(l+1))
  rw [Nat.mul_succ]
  exact positive _

theorem reflectPos {x a : Int} (p : 0<x) (q : 0<x*a) : 0<a := by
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

theorem ltScale {x a b : Int} (p : 0<x) (q : a<b) : x*a<x*b := by
  apply (gap _ _).mpr
  rw [←timesSub]
  exact mulPos p ((gap _ _).mp q)

theorem ltUnscale {x a b : Int} (p : 0<x) (q : x*a<x*b) : a<b := by
  have r := (gap _ _).mp q
  rw [←timesSub] at r
  exact (gap _ _).mpr (reflectPos p r)

theorem weakStrict {a b c : Int} (p : a≤b) (q : b<c) : a<c :=
  tri (orderJoin p (show (1:Int)≤1 from Int.NonNeg.mk 0)) q


theorem refl (x : Int) : x≤x :=
  Eq.mpr (congrArg Int.NonNeg (diag x)) (Int.NonNeg.mk 0)

theorem weak {x y : Int} (p : x < y) : x ≤ y := by
  apply tri (b:=x+1) _ p
  change Int.NonNeg (x+1-x)
  rw [comm x, Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk 1

theorem diff (x y : Int) : -(y-x)=x-y := by
  rw [Int.sub_eq_add_neg,flipSum,Int.neg_neg,comm]
  rfl

theorem noLt {x y : Int} (p : x ≤ y) : ¬ y<x := by
  intro q
  have h := (gap y x).mp q
  change Int.NonNeg (x-y-1) at h
  obtain ⟨n,e⟩ := Int.le.dest_sub p
  rw [←diff x y, e, Int.sub_eq_add_neg, ←flipSum] at h
  change Int.NonNeg (Int.negSucc n) at h
  cases h

theorem order {x y : Int} (p : ¬ y<x) : x≤y := by
  change Int.NonNeg (y-x)
  cases e : y-x with
  | ofNat n => exact Int.NonNeg.mk n
  | negSucc n =>
    apply False.elim
    apply p
    apply (gap y x).mpr
    change Int.NonNeg (x-y-1)
    rw [←diff x y, e]
    change Int.NonNeg (Int.ofNat n+1-1)
    rw [comm (Int.ofNat n),Int.sub_eq_add_neg,asc,comm (Int.ofNat n),←asc,inverse,comm 0,Int.add_zero]
    exact Int.NonNeg.mk _

theorem anti {x y : Int} (p : x≤y) (q : y≤x) : x=y := by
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


end SignedOrderCore
