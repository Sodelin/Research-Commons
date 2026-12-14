import RationalAnchor
set_option autoImplicit false
namespace RationalAnchor
open ModulusZone RelationalTail SignedOrderCore PairArithmetic
variable {q x : Value} {k : Int}

private def lo (q : Value) (p : 0<k) : Value :=
  ⟨k*q.v-q.d,k*q.d,mulPos p q.pos⟩
private def hi (q : Value) (p : 0<k) : Value :=
  ⟨k*q.v+q.d,k*q.d,mulPos p q.pos⟩

private theorem reverse_lt (a b c : Int) : a-b<c ↔ a<c+b := by
  constructor
  · intro h
    have t := orderJoin h (refl b)
    change (a-b+1)+b≤c+b at t
    rw [asc,comm (1:Int),←asc,Int.sub_eq_add_neg,asc a,comm (-b),inverse,Int.add_zero] at t
    exact t
  · intro h
    have t := orderJoin h (refl (-b))
    change (a+1)+ -b≤(c+b)+ -b at t
    rw [asc,comm (1:Int),←asc,asc c,inverse,Int.add_zero] at t
    exact t

private theorem left (p : 0<k) : lt (lo q p) x ↔ k*(q.v*x.d-x.v*q.d)<x.d*q.d := by
  unfold lt lo
  dsimp only
  rw [subTimes,slide,switch x.v k,timesSub,timesComm x.d q.d]
  exact (reverse_lt _ _ _).trans ((show k*(q.v*x.d)<k*(x.v*q.d)+q.d*x.d ↔
    k*(q.v*x.d)<q.d*x.d+k*(x.v*q.d) by rw [comm (q.d*x.d)]).trans (reverse_lt _ _ _).symm)

private theorem right (p : 0<k) : lt x (hi q p) ↔ k*(x.v*q.d-q.v*x.d)<q.d*x.d := by
  unfold lt hi
  dsimp only
  rw [distributeLeft,slide,switch x.v k,timesSub,comm (k*(q.v*x.d))]
  exact (reverse_lt _ _ _).symm

theorem cauchy_of_at {F : Family} (a : At F q) : Cauchy F := by
  intro i pi
  have p := mulPos (positive 1) pi
  have z : 2*i*(q.v*q.d-q.v*q.d)<q.d*q.d := by
    rw [diag,Int.mul_zero]
    exact mulPos q.pos q.pos
  obtain ⟨u,hu,n,h⟩ := (a _).1.mpr ((left p).mpr z)
  obtain ⟨v,hv,m,g⟩ := (a _).2.mpr ((right p).mpr z)
  refine ⟨n+m,?_⟩
  intro x y hx hy bad
  rcases split bad q with l|r
  · exact noLt l ((left p).mp (RelationalTail.pos hu (h y (lower_cutoff (Nat.le_add_right _ _) hy))))
  · exact noLt r ((right p).mp (RelationalTail.pos hv (g x (lower_cutoff (Nat.le_add_left _ _) hx))))

theorem iff_cauchy {F : Family} (e : ExactOften F q) : At F q ↔ Cauchy F :=
  ⟨cauchy_of_at,strict e⟩

#print axioms cauchy_of_at
#print axioms iff_cauchy
end RationalAnchor
