import SignedHornerTaylor1925
set_option autoImplicit false
namespace SmallSampleTaylor
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open MovingWindow (atom)
open OrientedCut (neg)
open RealLinear (mul)
open GaugeReplay (carryLe carryAdd)
open CubicTiltFTC (prod)
open CubicCellBudget (width)
open FiniteHornerModulus (eval)
open FiniteHornerDerivative (derivative)
open SignedHornerControl (budget)
open FiniteIntervalBounds (Bounded)
open OptionalTailBudget (AbsAtMost)
open RationalTaylorReserve (scaled)
open SignedOrderCore PairArithmetic

def step (N : Int) (P : 0<N) : Value := ⟨1,N,P⟩
def reserve (L N : Int) (P : 0<L) (Q : 0<N) : Value :=
  step (8*L*N) (mulPos (mulPos (positive 7) P) Q)

private theorem cap {C L N : Int} (P : 0<L) (Q : 0<N) (H : 8*L*C≤N) :
    le (mul (mul (step N Q) (step N Q)) (atom C)) (scaled 1 (reserve L N P Q)) := by
  change (1*1*C)*(8*L*N) ≤ (1*1)*(N*N*1)
  simp only [Int.one_mul,Int.mul_one]
  have p := rightScale Q H
  rwa [slide (8*L) C N,switch (8*L) C N] at p

private theorem pos_term {L N : Int} {d : Value} (P : 0<L) (Q : 0<N)
    (H : d.d≤(2*L)*d.v) :
    le (scaled 4 (reserve L N P Q)) (mul (step N Q) d) := by
  change (4*1)*(N*d.d) ≤ (1*d.v)*(8*L*N)
  simp only [Int.one_mul,Int.mul_one]
  have p := scale Q (scale (positive 3) H)
  change N*(4*d.d) ≤ N*(4*((2*L)*d.v)) at p
  rw [switch N 4 d.d,←slide 4 (2*L) d.v,←slide 4 2 L] at p
  change 4*(N*d.d) ≤ N*((8*L)*d.v) at p
  rw [switch N (8*L) d.v,←slide (8*L) N d.v,timesComm ((8*L)*N) d.v] at p
  exact p

private theorem negative_term {L N : Int} {d : Value} (P : 0<L) (Q : 0<N)
    (H : d.d≤(2*L)*(-d.v)) :
    le (mul (step N Q) d) (scaled (-4) (reserve L N P Q)) := by
  have p := pos_term (d:=neg d) P Q H
  change (4*1)*(N*d.d) ≤ (1*(-d.v))*(8*L*N) at p
  rw [Int.mul_one,Int.one_mul,timesComm (-d.v),timesNeg] at p
  have w := negOrder p
  rw [Int.neg_neg,timesComm (8*L*N) d.v] at w
  change (1*d.v)*(8*L*N) ≤ (-4*1)*(N*d.d)
  rw [Int.one_mul,Int.mul_one,timesComm (-4),timesNeg,timesComm (N*d.d) 4]
  exact w

private theorem error {M L N : Int} {x y t : Value} (pM : 0<M) (P : 0<L) (Q : 0<N)
    (cs : List Value) (H : 8*L*budget M cs≤N) (xy : lt x y)
    (BX : Bounded M x) (BY : Bounded M y) (BT : Bounded M t) (xt : le x t) (ty : le t y)
    (E : Same (width x y) (step N Q)) :
    AbsAtMost (scaled 1 (reserve L N P Q)) (SignedHornerTaylor.residual cs x y t) := by
  have S := SignedHornerTaylor.bound pM cs xy BX BY BT xt ty
  have W : Same (SignedHornerTaylor.squareBudget M cs x y)
      (mul (mul (step N Q) (step N Q)) (atom (budget M cs))) := prod (prod E E) rfl
  have G := carryLe W.symm rfl (cap P Q H)
  exact ⟨CircleChart.trans S.1 G,CircleChart.trans S.2 G⟩

/-- One small sample plus the Bézout slope guard forces a grid bracket or zero.
    The paired in-window offsets are supplied; no root is assumed. -/
theorem event {M L N : Int} {a b x t y : Value} (pM : 0<M) (P : 0<L) (Q : 0<N)
    (cs : List Value) (H : 8*L*budget M cs≤N)
    (g : StepMesh.Grid (RationalProgram.need a b (QuotientPacket.expression cs) (reserve L N P Q).d) a b)
    (AX : PoleFixture.In a b x) (AY : PoleFixture.In a b y)
    (xt : lt x t) (ty : lt t y)
    (BX : Bounded M x) (BT : Bounded M t) (BY : Bounded M y)
    (EL : Same (width x t) (step N Q)) (ER : Same (width t y) (step N Q))
    (C : le (scaled (-1) (reserve L N P Q)) (eval t cs) ∧
      le (eval t cs) (scaled 1 (reserve L N P Q)))
    (Slope : RationalProgram.Away (2*L) (eval t (derivative cs))) :
    GeneratedGridSigns.leafEvent (QuotientPacket.expression cs) g := by
  have U := error pM P Q cs H xt BX BT BT (weak xt) (refl _) EL
  have V := error pM P Q cs H ty BT BY BT (refl _) (weak ty) ER
  let d := mul (step N Q) (eval t (derivative cs))
  have E : Same (mul (width t y) (eval t (derivative cs))) d := prod ER rfl
  have ⟨EL',ER'⟩ := SignedHornerTaylor.even_reads cs (same_trans EL ER.symm)
  have left := same_trans EL' (carryAdd (carryAdd rfl (WindowPacket.neg_same E)) rfl)
  have right := same_trans ER' (carryAdd (carryAdd rfl E) rfl)
  have margin : le (scaled 4 (reserve L N P Q)) d ∨ le d (scaled (-4) (reserve L N P Q)) := by
    rcases Slope with h|h
    · exact .inl (pos_term P Q h)
    exact .inr (negative_term P Q h)
  refine RationalTaylorReserve.grid_event (QuotientPacket.safe cs) (positive 0) g AX AY C
    ⟨?_,U.2⟩ ⟨?_,V.1⟩ ?_ ?_ margin
  · have E := Spike.Stack.Twin.Secant.Strip.Survey.Directed.flip U.1
    change le (neg (scaled 1 (reserve L N P Q))) (neg (SignedHornerTaylor.residual cs x t t)) at E
    exact E
  · have E := Spike.Stack.Twin.Secant.Strip.Survey.Directed.flip V.2
    rw [OrientedCut.involution] at E
    exact E
  · rw [QuotientPacket.expression_eval]
    exact left
  rw [QuotientPacket.expression_eval]
  exact right

theorem rejected_center {L N : Int} (P : 0<L) (Q : 0<N) {v : Value}
    (Reject : ¬ RationalProgram.Away (reserve L N P Q).d v) :
    le (scaled (-1) (reserve L N P Q)) v ∧ le v (scaled 1 (reserve L N P Q)) := by
  have A := Int.lt_of_not_ge (fun h => Reject (.inl h))
  have B := Int.lt_of_not_ge (fun h => Reject (.inr h))
  change (-1*1)*v.d ≤ v.v*(8*L*N) ∧ v.v*(8*L*N) ≤ (1*1)*v.d
  change (8*L*N)*v.v < v.d at A
  change (8*L*N)*(-v.v) < v.d at B
  have BB := negOrder (weak B)
  rw [timesNeg,Int.neg_neg,timesComm (8*L*N) v.v] at BB
  rw [Int.mul_one,Int.one_mul, timesComm (-1),timesNeg,timesComm v.d 1, Int.one_mul]
  exact ⟨BB,by rw [timesComm]; exact weak A⟩

#print axioms rejected_center
#print axioms event
end SmallSampleTaylor
