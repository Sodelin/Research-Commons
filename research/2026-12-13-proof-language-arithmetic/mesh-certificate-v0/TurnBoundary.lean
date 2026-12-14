import TurnSoftCheck
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site SameSite)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}

def opposite (S : Site) : Site := ⟨CircleCover.reflect S.x,CircleCover.reflect S.y⟩

theorem opposite_sample (a : Sample k S A) : Sample k (opposite S) (antipode A) :=
  ⟨antipode_unit a.1,CircleCover.push a.2.1,CircleCover.push a.2.2⟩

theorem opposite_circle (s : Circle S) : Circle (opposite S) := by
  apply RealTurn.circle
  intro k h
  obtain ⟨A,w⟩ := RealTurn.dense s _ h
  exact ⟨antipode A,opposite_sample w⟩

private theorem flip_hit (h : hit k A B) : hit k B (antipode A) := by
  have e : det B.num (antipode A).num=det A.num B.num := by
    dsimp only [det,antipode]
    rw [timesNeg,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm,
      timesComm B.num.2,timesComm B.num.1]
    rfl
  rw [hit,e]
  change B.den*A.den≤_
  rw [timesComm]
  exact h

theorem swap_side {i : Bool} (c : Circle C) (s : Circle S) (w : Side C S i) :
    Side C (opposite S) (!i) := by
  cases i
  · obtain ⟨m,h,r⟩ := eventually_hit (show Positive S C from w)
    obtain ⟨A,p⟩ := RealTurn.dense s _ (ChartOrder.prec h)
    obtain ⟨B,q⟩ := RealTurn.dense c _ (ChartOrder.prec h)
    exact realize h q (opposite_sample p) (flip_hit (r m (refl _) _ _ p q))
  obtain ⟨m,h,r⟩ := eventually_hit (show Positive C S from w)
  obtain ⟨A,p⟩ := RealTurn.dense s _ (ChartOrder.prec h)
  obtain ⟨B,q⟩ := RealTurn.dense c _ (ChartOrder.prec h)
  exact realize h (opposite_sample p) q (antipode_hit (r m (refl _) _ _ q p))

private theorem same (S : Site) : SameSite S S :=
  ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem pause (s : Circle S) (e : SameSite S T) : Short S T := by
  obtain ⟨j,_,c,u,q⟩ := avoid 1 (fun _ => S) (fun _ _ => s)
  have p := q 0 (Nat.zero_lt_succ _)
  exact .inr ⟨_,_,c,p,move (same _) e p⟩

private theorem no_hit (A : Vertex) (k : Int) : ¬good k A (antipode A) := by
  have h : det A.num (antipode A).num=0 := by
    dsimp only [det,antipode]
    rw [timesNeg,timesNeg,timesComm A.num.2,diag]
  intro f
  rcases f with t|t
  · rw [hit,h,Int.mul_zero] at t
    exact noLt t (mulPos A.pos (antipode A).pos)
  rw [hit,reverse,h,Int.neg_zero,Int.mul_zero] at t
  exact noLt t (mulPos (antipode A).pos A.pos)

theorem excluded (s : Circle S) (e : SameSite (opposite S) T) : ¬Short S T := by
  rintro (g|⟨C,i,c,x,y⟩)
  · obtain ⟨m,h,r⟩ := guard g
    obtain ⟨A,p⟩ := RealTurn.dense s _ (ChartOrder.prec h)
    exact no_hit A m (r A _ p (RealTurn.copy e (opposite_sample p)))
  have a := swap_side c s x
  have u : SameSite T (opposite S) :=
    ⟨fun p => ⟨(e.1 p).1.symm,(e.1 p).2.symm⟩,fun p => ⟨(e.2 p).1.symm,(e.2 p).2.symm⟩⟩
  have w := exclusive c (opposite_circle s) a (move (same _) u y)
  cases i <;> exact Bool.noConfusion w

variable {n : Nat} {X : Vertices} {F : Nat → Vertex}

/-- Even a single antipodal edge prevents acceptance at every precision. -/
theorem blocked (c : ∀ i, i≤n → Circle (X i)) (p : Frame n X k F)
    (i : Nat) (h : i<n) (e : SameSite (opposite (X i)) (X (i+1))) :
    softEmit n k F=none := by
  cases v : softEmit n k F with
  | none => rfl
  | some z => exact False.elim (excluded (c i (Nat.le_of_lt h)) e ((soft_accept c p v).1.2 i h))

theorem still (s : Circle S) (e : SameSite S T) (h : threshold 2≤k)
    (p : Sample (precision k) S (F 0)) (q : Sample (precision k) T (F 1)) :
    softEmit 1 k F=some 0 := by
  let Y : Vertices := fun j => if j=0 then S else T
  have v : Frame 1 Y k F := by
    intro j u
    cases j with
    | zero => exact p
    | succ i =>
      have t := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ u)
      rw [t]
      exact q
  have a : Transverse 1 Y (embed (axis 1 F)) (labels 1 F) :=
    ⟨RealTurn.embedded (certified _ _), fun i l => sound (n:=2) (X:=Y)
        (fun j u => trimSample (threshold_pos 2) h (v j (Nat.le_of_lt_succ u))) (Nat.succ_le_succ l)⟩
  have z := exclusive a.1 s (a.2 0 (Nat.zero_le _)) (move (same _)
    (show SameSite T S from
       ⟨fun r => ⟨(e.1 r).1.symm,(e.1 r).2.symm⟩,fun r => ⟨(e.2 r).1.symm,(e.2 r).2.symm⟩⟩)
    (a.2 1 (Nat.le_refl _)))
  have r : testRow k F (labels 1 F) 1=true := by
    rw [testRow,if_pos z];rfl
  rw [softEmit,if_pos h,if_pos r]
  change some (flux (signs F) (labels 1 F) 1)=some 0
  rw [flux,z]
  cases signs F 0 <;> cases labels 1 F 1 <;> rfl

#print axioms opposite_sample
#print axioms opposite_circle
#print axioms swap_side
#print axioms pause
#print axioms excluded
#print axioms blocked
#print axioms still
end TurnFlux
