import CircleInverse
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open SimplePole (mag imag)
open AdjacentSplice (Same)
open EndpointMotion (add)
variable {A B C D : Vertex} {l q x y z : Value} {i j m : Nat}

theorem gap_change (e : Coincide A C) (f : Coincide B D) :
    sqGap B.num A.num B.den A.den*sq (D.den*C.den)=
    sqGap D.num C.num D.den C.den*sq (B.den*A.den) := by
  have r (g : Int × Int → Int) (a : g A.num*C.den=g C.num*A.den)
      (b : g B.num*D.den=g D.num*B.den) :
      (g B.num*A.den - g A.num*B.den)*(D.den*C.den)=
      (g D.num*C.den - g C.num*D.den)*(B.den*A.den) := by
    have u := congrArg (fun t => t*(A.den*C.den)) b
    have v := congrArg (fun t => t*(B.den*D.den)) a
    dsimp only at u v
    rw [subTimes,subTimes]
    simp only [slide,switch,timesComm] at u v ⊢
    rw [u,v]
  have adj (u v : Int) : sq (u*v)=sq u*sq v := by
    unfold sq
    rw [slide,switch v u,←slide]
  unfold sqGap
  rw [distributeLeft,distributeLeft,←adj,←adj,←adj,←adj,
    r Prod.fst e.1 f.1, r Prod.snd e.2 f.2]

theorem raw_credit (e : Coincide A C) (f : Coincide B D) (h : Bottom A B l) :
    Bottom C D l := by
  have d := mulPos D.pos C.pos
  have p := mulPos B.pos A.pos
  have r := rightScale (mulPos d d) h.2
  change _*sq (D.den*C.den) ≤ _*sq (D.den*C.den) at r
  rw [slide,slide 16,slide 16,slide _ (sq l.d),timesComm (sq l.d),←slide _ (sq (D.den*C.den)),
    gap_change e f] at r
  refine ⟨h.1,?_⟩
  apply unscale (mulPos p p)
  simp only [sq,slide,switch,timesComm] at r ⊢
  exact r

theorem credit_iff (e : Coincide A C) (f : Coincide B D) :
    Bottom A B l ↔ Bottom C D l :=
  ⟨raw_credit e f,raw_credit (coincidence_sym e) (coincidence_sym f)⟩

def On (x : Value) := le (atom 0) x ∧ le x (atom 1)
def Before (i : Nat) (x : Value) (j : Nat) (y : Value) := i<j ∨ (i=j ∧ le x y)

theorem ordered_route (h : Route i x j y) : On x ∧ On y ∧ Before i x j y := by
  induction h with
  | part a b c => exact ⟨⟨a,trans b c⟩,⟨trans a b,c⟩,.inr ⟨rfl,b⟩⟩
  | axis i =>
    have g : le (atom 0) (atom 1) := weak (positive 0)
    exact ⟨⟨g,refl _⟩,⟨refl _,g⟩,.inl (Nat.lt_succ_self _)⟩
  | join _ _ p q =>
    refine ⟨p.1,q.2.1,?_⟩
    rcases p.2.2 with a|⟨rfl,a⟩ <;> rcases q.2.2 with b|⟨rfl,b⟩
    · exact .inl (Nat.lt_trans a b)
    · exact .inl a
    · exact .inl b
    exact .inr ⟨rfl,trans a b⟩

theorem route_of (a : On x) (b : On y) (c : Before i x j y) : Route i x j y := by
  rcases c with p|⟨rfl,p⟩
  · have t : le (atom 0) (atom 1) := weak (positive 0)
    have r : Route i x j (atom 0) := by
      induction p with
      | refl => exact .join (.part a.1 a.2 (refl _)) (.axis i)
      | step _ h => exact .join (.join h (.part (refl _) t (refl _))) (.axis _)
    exact .join r (.part (refl _) b.1 b.2)
  exact .part a.1 p b.2
#print axioms gap_change
#print axioms raw_credit
#print axioms credit_iff
#print axioms ordered_route
#print axioms route_of
end CircleChart
