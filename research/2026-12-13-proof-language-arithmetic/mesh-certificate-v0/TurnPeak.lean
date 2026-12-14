import TurnJointCost
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}
variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}


variable {O : Vertex} {R : Site} {b c : Nat}

private theorem sym (P Q : Vertex) : dot P Q=dot Q P := by
  rw [dot,dot,timesComm P.num.1,timesComm P.num.2]

private theorem normal_det (P Q : Vertex) : det (normal P).num (normal Q).num=det P.num Q.num := by
  change P.num.2*(-Q.num.1)-(-P.num.1)*Q.num.2=P.num.1*Q.num.2-P.num.2*Q.num.1
  rw [timesNeg,timesComm (-_),timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm,timesComm Q.num.2]
  rfl

private theorem project (p : UnitVertex P) (Q U : Vertex) :
    det Q.num P.num*det U.num P.num =
    P.den*P.den*dot U Q-dot U P*dot P Q := by
  have r := plucker (normal P).num U.num (normal Q).num P.num
  rw [normal_dot,normal_dot,normal_dot,reverse (normal Q).num U.num,normal_dot,normal_det,
    reverse Q.num P.num,show dot P P=P.den*P.den from p,sym Q P,sym Q U,sym P U,
    timesNeg,timesComm (-_),timesNeg,timesComm _ (det Q.num P.num)] at r
  have h := congrArg Neg.neg r
  rw [Int.neg_neg,flipSum,Int.neg_neg,comm] at h
  exact h.symm

theorem half_angle (p : UnitVertex P) (q : UnitVertex Q) (U : Vertex) :
    det Q.num P.num*(det U.num P.num*Q.den+det U.num Q.num*P.den)=
    (P.den*Q.den+dot P Q)*(dot U Q*P.den-dot U P*Q.den) := by
  have r := project q P U
  rw [reverse Q.num P.num,timesComm (-_),timesNeg,timesComm _ (det Q.num P.num),sym Q P] at r
  have t := congrArg Neg.neg r
  rw [Int.neg_neg,diff] at t
  rw [distribute,←slide,←slide (det Q.num P.num),project p,t,subTimes,subTimes,subJoin,
     timesSub,distributeLeft,distributeLeft]
  apply anti <;> simp only [slide,switch,timesComm,comm] <;> exact refl _


def AheadOf (U P Q : Vertex) := dot U Q*P.den ≤ dot U P*Q.den

private theorem bound (p : UnitVertex P) (q : UnitVertex Q) : 0≤P.den*Q.den+dot P Q := by
  apply unscale (show 0<2*(P.den*Q.den) from mulPos (positive 1) (mulPos P.pos Q.pos))
  rw [Int.mul_zero,←gap_sum p q]
  exact orderJoin (CircleChart.nn _) (CircleChart.nn _)

private theorem sub_nonpos {x y : Int} (h : x≤y) : x-y≤0 := by
  have t := orderJoin h (refl (-y))
  rw [inverse] at t
  exact t

theorem behind (p : UnitVertex P) (q : UnitVertex Q) (a : AheadOf U P Q)
    (t : 0<det Q.num P.num) :
    det U.num P.num*Q.den + det U.num Q.num*P.den ≤ 0 := by
  apply unscale t
  rw [Int.mul_zero,half_angle p q]
  have h := CircleChart.scale0 (bound p q) (sub_nonpos a)
  rw [Int.mul_zero] at h
  exact h

private theorem negate (g : x + y ≤ 0) : x ≤ -y := by
  have t := orderJoin g (refl (-y))
  rw [asc,inverse,Int.add_zero,comm 0,Int.add_zero] at t
  exact t

private theorem transfer (e : det U.num P.num*Q.den + det U.num Q.num*P.den ≤ 0)
    (hk : 0<k) (h : hit k U P) : hit k Q U := by
  have z := negate e
  rw [timesComm (det U.num Q.num),←timesNeg,←reverse] at z
  have t := tri (rightScale Q.pos h) (by rw [slide k]; exact scale hk z)
  rw [switch k] at t
  apply unscale P.pos
  rw [timesComm U.den P.den,slide] at t
  rw [timesComm Q.den]
  exact t

private theorem enough_space (hk : 0<k) (h : hit k Q P) : apart (stock k) Q P := by
  have g := orderJoin (orderJoin h h) (hit_strict hk h)
  unfold apart stock
  change Q.den*P.den+Q.den*P.den+1 ≤ _
  rw [distributeLeft,Int.one_mul,slide,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  exact g

theorem maximum_miss (u : UnitVertex U) (p : UnitVertex P) (q : UnitVertex Q)
    (a : AheadOf U P Q) (hk : 0<k) (h : hit k Q P) :
    hit (stock k) P U ∨ hit (stock k) Q U := by
  have t := behind p q a (hit_strict hk h)
  have s : 0<stock k := orderJoin (weak (mulPos (positive 1) hk)) (refl _)
  rcases separated q p u (enough_space hk h) with (r|r)|(r|r)
  · exact .inr r
  · rw [comm] at t
    exact .inl (transfer t s r)
  · exact .inl r
  exact .inr (transfer t s r)

theorem ahead_trans (a : AheadOf U P Q) (b : AheadOf U Q A) : AheadOf U P A := by
  have g := scale A.pos a
  have t := scale P.pos b
  apply unscale Q.pos
  simp only [AheadOf,slide,switch,timesComm] at g t ⊢
  exact tri t g

def peak (U : Vertex) (F : Nat → Vertex) : Nat → Nat
  | 0 => 0
  | n+1 => let i := peak U F n
           if dot U (F (n+1))*(F i).den ≤ dot U (F i)*(F (n+1)).den then i else n+1

theorem peak_ok (n : Nat) (U : Vertex) (F : Nat → Vertex) :
    peak U F n ≤ n ∧ ∀ j, j≤n → AheadOf U (F (peak U F n)) (F j) := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro j h
    rw [Nat.eq_zero_of_le_zero h]
    exact refl _
  | succ n ih =>
    rw [peak]
    by_cases h : dot U (F (n+1))*(F (peak U F n)).den ≤ dot U (F (peak U F n))*(F (n+1)).den
    · rw [if_pos h]
      refine ⟨Nat.le_succ_of_le ih.1,?_⟩
      intro j e
      rcases Nat.eq_or_lt_of_le e with z|z
      · rw [z];exact h
      exact ih.2 j (Nat.le_of_lt_succ z)
    rw [if_neg h]
    refine ⟨Nat.le_refl _,?_⟩
    intro j e
    rcases Nat.eq_or_lt_of_le e with z|z
    · rw [z];exact refl _
    exact ahead_trans (order (fun l => h (weak l))) (ih.2 j (Nat.le_of_lt_succ z))

def IncomingHit (n : Nat) (k : Int) (F : Nat → Vertex) :=
  ∀ j, j≤n → ∃ i, i≤n ∧ hit k (F i) (F j)

theorem cover_stock (f : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k) (h : IncomingHit n k F)
    (u : UnitVertex U) : ∃ i, i≤n ∧ hit (stock k) (F i) U := by
  obtain ⟨m,w⟩ := peak_ok n U F
  obtain ⟨j,l,g⟩ := h _ m
  rcases maximum_miss u (f _ m) (f j l) (w j l) hk g with a|a
  · exact ⟨_,m,a⟩
  exact ⟨j,l,a⟩

#print axioms half_angle
#print axioms behind
#print axioms maximum_miss
#print axioms ahead_trans
#print axioms peak_ok
#print axioms cover_stock
end TurnFlux
