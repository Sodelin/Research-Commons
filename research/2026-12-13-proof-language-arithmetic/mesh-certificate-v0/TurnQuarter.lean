import TurnNoLoss
set_option autoImplicit false
namespace TurnFlux.NoLoss
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle)
open TurnPair (det)
variable {n i j l d : Nat} {F : Nat → Vertex} {k : Int} {X : Vertices}
variable {A B C D : Vertex}

private theorem limit (p : UnitVertex A) (q : UnitVertex B) (h : hit 1 A B) :
    det A.num B.num=A.den*B.den := by
  have u := (RealTurn.bar_sample (RealTurn.fix p (positive 0))).1
  unfold hit at h
  rw [Int.one_mul] at h
  apply anti _ h
  rw [←TurnPair.bar_cross]
  exact (CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit u q) true)).2

private theorem zero {x : Int} (e : sq x=0) : x=0 := by
  by_cases h : 0<x
  · exact False.elim (noLt (show sq x≤0 from e ▸ refl _) (mulPos h h))
  by_cases g : 0< -x
  · have t := mulPos g g
    rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg] at t
    exact False.elim (noLt (show sq x≤0 from e ▸ refl _) t)
  have f := negOrder (order g)
  rw [Int.neg_zero,Int.neg_neg] at f
  exact anti (order h) f

theorem rightAngle (p : UnitVertex A) (q : UnitVertex B) (h : hit 1 A B) : dot A B=0 := by
  have t := norm_pair p q
  rw [limit p q h] at t
  have g := congrArg (fun z : Int => z+ -sq (A.den*B.den)) t
  dsimp only at g
  rw [asc,inverse,Int.add_zero] at g
  exact zero g

private theorem pullZero {x y : Int} (p : 0<x) (e : x*y=0) : y=0 := by
  apply anti <;> apply unscale p <;> rw [Int.mul_zero,e] <;> exact refl _

theorem straight (p : UnitVertex A) (q : UnitVertex B) (r : UnitVertex C)
    (e : hit 1 A B) (f : hit 1 B C) : det A.num C.num=0 := by
  have t := plucker (normal B).num A.num B.num C.num
  have s : dot B A=dot A B := by rw [dot,dot,timesComm B.num.1,timesComm B.num.2]
  rw [normal_dot,normal_dot,normal_dot,s,rightAngle p q e,rightAngle q r f,
    zeroTimes,zeroTimes,Int.add_zero,show dot B B=B.den*B.den from q] at t
  exact pullZero (mulPos B.pos B.pos) t.symm

theorem quarter (p : UnitVertex A) (q : UnitVertex B) (r : UnitVertex C) (s : UnitVertex D)
    (e : hit 1 A B) (f : hit 1 B C) (g : hit 1 C D) : hit 1 D A := by
  have t := plucker A.num B.num C.num D.num
  rw [straight p q r e f,zeroTimes,limit p q e,limit q r f,limit r s g,reverse D.num A.num,
    timesComm (-_),timesNeg] at t
  have z := congrArg (fun x : Int => x+(B.den*C.den)*det D.num A.num) t
  dsimp only at z
  rw [asc,comm (-_),inverse,Int.add_zero,comm 0,Int.add_zero] at z
  unfold hit
  rw [Int.one_mul]
  apply unscale (mulPos B.pos C.pos)
  rw [←z]
  simp only [timesComm,slide,switch]
  exact refl _

theorem panel_one (c : ∀ i, i≤n → UnitVertex (F i)) (h : covers n 1 F=true) :
    (panel n 1 F).isSome=true := by
  have t := covers_iff.mp h
  obtain ⟨l,w,g⟩ := t n (Nat.le_refl _)
  obtain ⟨j,v,f⟩ := t l w
  obtain ⟨i,u,e⟩ := t j v
  have b := Nat.le_refl n
  have s := quarter (c i u) (c j v) (c l w) (c n b) e f g
  apply hunt_all u v w b
  apply covers_iff.mpr
  intro m z
  rcases up_to_3 z with rfl|rfl|rfl|rfl
  · exact ⟨3,by decide,s⟩
  · exact ⟨0,by decide,e⟩
  · exact ⟨1,by decide,f⟩
  exact ⟨2,by decide,g⟩

theorem all_positive (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (h : covers n k F=true) : (panel n k F).isSome=true := by
  by_cases w : 1<k
  · exact panel_same c w h
  have e := anti (order w) hk
  subst k
  exact panel_one c h

theorem all_framed (c : ∀ i, i≤n → Circle (X i)) (hk : 0<k)
    (f : Frame n X k F) (h : covers n k F=true) :
    ∃ p, panel n k F=some p ∧ Cert n X p := by
  have t := all_positive (fun i b => (f i b).1) hk h
  cases g : panel n k F with
  | none => rw [g] at t; contradiction
  | some p => exact ⟨p,rfl,panel_ok c hk f g⟩

#print axioms rightAngle
#print axioms straight
#print axioms quarter
#print axioms panel_one
#print axioms all_positive
#print axioms all_framed
end TurnFlux.NoLoss
