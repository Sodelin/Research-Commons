import PolynomialPrimitiveBuilder
set_option autoImplicit false
namespace PolynomialIntegralLinearity
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open FiniteHornerModulus (eval)
open PolynomialPrimitiveBuilder (divide_degree tail primitive graph)
open CutHost (Point)
open CutAudit (lt)
open RealWindow (Span readings)
open NamedGraph (Agree)
open RationalCancellationTransfer (image)
open RelationalTail (Family Supply Cauchy Late)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair assemble)
variable {a b : Value}

def merge : List Value → List Value → List Value
  | [], ds => ds
  | cs, [] => cs
  | c::cs, d::ds => add c d :: merge cs ds

private theorem add_zero (v : Value) : Same (add v (atom 0)) v := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm v.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm v.d 1,Int.one_mul]

private theorem carry_mul {u v : Value} (x : Value) (h : Same u v) :
    Same (mul x u) (mul x v) := by
  dsimp only [Same,mul]
  have q := congrArg (fun z : Int=>x.v*x.d*z) (show u.v*v.d=v.v*u.d from h)
  simp only [slide,timesComm,switch] at q ⊢
  exact q

private theorem distribute_value (x u v : Value) :
    Same (mul x (add u v)) (add (mul x u) (mul x v)) := by
  dsimp only [Same,mul,add,AdjacentSplice.plus]
  conv =>
    lhs
    simp only [timesComm,slide,switch,distribute,distributeLeft]
  conv =>
    rhs
    simp only [timesComm,slide,switch,distribute,distributeLeft]

private theorem divide_add (i : Nat) (u v : Value) :
    Same (divide_degree i (add u v)) (add (divide_degree i u) (divide_degree i v)) := by
  dsimp only [Same,divide_degree,add,AdjacentSplice.plus]
  conv =>
    lhs
    simp only [timesComm,slide,switch,distribute,distributeLeft]
  conv =>
    rhs
    simp only [timesComm,slide,switch,distribute,distributeLeft]

theorem tail_add (x : Value) (i : Nat) (cs ds : List Value) :
    Same (eval x (tail i (merge cs ds))) (add (eval x (tail i cs)) (eval x (tail i ds))) := by
  induction cs generalizing ds i with
  | nil =>
    cases ds <;>
      change Same _ (add (atom 0) _)
    all_goals
      rw [Spike.Stack.symV]
      exact (add_zero _).symm
  | cons c cs ih =>
    cases ds with
    | nil => exact (add_zero _).symm
    | cons d ds =>
      have m := ih (i+1) ds
      change Same (add (mul x (eval x (tail (i+1) (merge cs ds)))) (divide_degree i (add c d)))
        (add (add (mul x (eval x (tail (i+1) cs))) (divide_degree i c))
          (add (mul x (eval x (tail (i+1) ds))) (divide_degree i d)))
      rw [Spike.Stack.exchange (mul x (eval x (tail (i+1) cs))) (divide_degree i c)
        (mul x (eval x (tail (i+1) ds))) (divide_degree i d)]
      exact GaugeReplay.carryAdd (same_trans (carry_mul x m) (distribute_value _ _ _))
        (divide_add i c d)

theorem eval_add (x : Value) (cs ds : List Value) :
    Same (eval x (merge cs ds)) (add (eval x cs) (eval x ds)) := by
  induction cs generalizing ds with
  | nil =>
    cases ds <;>
      change Same _ (add (atom 0) _)
    all_goals
      rw [Spike.Stack.symV]
      exact (add_zero _).symm
  | cons c cs ih =>
    cases ds with
    | nil => exact (add_zero _).symm
    | cons d ds =>
      change Same (add (mul x (eval x (merge cs ds))) (add c d))
        (add (add (mul x (eval x cs)) c) (add (mul x (eval x ds)) d))
      rw [Spike.Stack.exchange]
      exact GaugeReplay.carryAdd (same_trans (carry_mul x (ih ds)) (distribute_value _ _ _)) rfl

theorem primitive_add (x C D : Value) (cs ds : List Value) :
    Same (eval x (primitive (add C D) (merge cs ds)))
      (add (eval x (primitive C cs)) (eval x (primitive D ds))) := by
  change Same (add (mul x (eval x (tail 0 (merge cs ds)))) (add C D))
    (add (add (mul x (eval x (tail 0 cs))) C) (add (mul x (eval x (tail 0 ds))) D))
  rw [Spike.Stack.exchange]
  exact GaugeReplay.carryAdd (same_trans (carry_mul x (tail_add x 0 cs ds)) (distribute_value _ _ _)) rfl

private theorem neg_same {x y : Value} (e : Same x y) : Same (OrientedCut.neg x) (OrientedCut.neg y) := by
  dsimp only [Same,OrientedCut.neg] at e ⊢
  rw [timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,timesComm y.d x.v,timesComm x.d y.v,e]

def prim (C : Value) (cs : List Value) (x : Value) := eval x (primitive C cs)
def delta (C : Value) (cs : List Value) (x y : Value) := CompletedPacket.increment (prim C cs) x y

theorem increment_add (x y C D : Value) (cs ds : List Value) :
    Same (delta (add C D) (merge cs ds) x y) (add (delta C cs x y) (delta D ds x y)) := by
  change Same (add (prim (add C D) (merge cs ds) y) (OrientedCut.neg (prim (add C D) (merge cs ds) x)))
    (add (add (prim C cs y) (OrientedCut.neg (prim C cs x)))
      (add (prim D ds y) (OrientedCut.neg (prim D ds x))))
  rw [Spike.Stack.exchange]
  have z := GaugeReplay.carryAdd (primitive_add y C D cs ds) (neg_same (primitive_add x C D cs ds))
  rw [Spike.Stack.negative] at z
  exact z

theorem rational (C D : Value) (cs ds : List Value) (ab : lt a b) {x y : Value}
    (ax : WindowSlope.le a x) (xy : lt x y) (yb : WindowSlope.le y b) :
    Agree (OrdinaryTag.ordinary (graph (merge cs ds)) x y) (NamedGraph.constant (add (delta C cs x y) (delta D ds x y))) := by
  have g := PolynomialPrimitiveBuilder.integrable (add C D) (merge cs ds) ab
  have e := WidthRemainderFTC.local_rational g (PolynomialPrimitiveBuilder.certificate (add C D) (merge cs ds)) x y ax xy yb
  have rr : Supply (NamedGraph.constant (delta (add C D) (merge cs ds) x y)) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  exact NamedGraph.trans rr e
    (by
      have h := increment_add x y C D cs ds
      have tr {u v : Value} (q : Same u v) : RelationalTail.Below (NamedGraph.constant u) (NamedGraph.constant v) := by
        intro j hj
        refine ⟨0,?_⟩
        rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ bad
        exact noLt (refl _) (RelationalTail.pos hj (GaugeReplay.carrySep q.symm rfl bad))
      exact ⟨tr h,tr h.symm⟩)


def name (a b : Value) (C : Value) (cs : List Value) (X Y : Point) :=
  difference (image (prim C cs) a b Y) (image (prim C cs) a b X)

private theorem observed (C : Value) (cs : List Value) (ab : lt a b)
    {X Y : Point} (s : Span a b X Y) : CalibrationCharacterization.Ready (name a b C cs X Y) := by
  have g := PolynomialPrimitiveBuilder.integrable C cs ab
  have e := PolynomialPrimitiveBuilder.represented C cs ab s
  have d := (OrdinaryTag.supply.mp g.1).2
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply d s
  have p : Supply (JointTailTransfer.paired (delta C cs) (NamedWindowTransfer.restrict a b X)
    (NamedWindowTransfer.restrict a b Y)) := JointTailTransfer.supply sx sy
  have sp : Supply (name a b C cs X Y) := fun n=>let ⟨v,t⟩ := p n;⟨v,(RationalCancellationTransfer.difference_late (prim C cs)).mp t⟩
  exact ⟨sp,(NamedGraph.trans (WindowRate.restriction g.1 g.2 s).1 ⟨e.2,e.1⟩ e).1⟩

theorem represented_names (C D : Value) (cs ds : List Value) (ab : lt a b)
    {X Y : Point} (s : Span a b X Y) :
    Agree (name a b (add C D) (merge cs ds) X Y)
      (pair (name a b C cs X Y) (name a b D ds X Y)) := by
  have f := observed (add C D) (merge cs ds) ab s
  have g := observed C cs ab s
  have h := observed D ds ab s
  have j := PiecewiseMesh.supply.mpr ⟨g.1,h.1⟩
  have k := PiecewiseMesh.close g.2 h.2
  apply (RelationalTail.same_iff f.1 j f.2 k).mpr
  apply JoinAudit.exact_enough f.1 j f.2 k
  intro n
  have d := PolynomialPrimitiveBuilder.dense (a:=a) (b:=b) cs
  obtain ⟨x,y,_,_,ax,xy,yb,l,r,_,_⟩ := RealWindow.edges d s n
  have xx := NamedWindowTransfer.from_late l ⟨ax,Spike.Stack.transV (weak xy) yb⟩
  have yy := NamedWindowTransfer.from_late r ⟨Spike.Stack.transV ax (weak xy),yb⟩
  have z (C : Value) (cs : List Value) : Late (name a b C cs X Y) n (delta C cs x y) :=
    (RationalCancellationTransfer.difference_late (prim C cs)).mp
      ⟨n,Nat.le_refl _,x,y,xx,yy,rfl⟩
  exact ⟨_,_,z _ _,assemble (z C cs) (z D ds),increment_add x y C D cs ds⟩

theorem represented (C D : Value) (cs ds : List Value) (ab : lt a b)
    {X Y : Point} (s : Span a b X Y) :
    Agree (readings (graph (merge cs ds)) a b X Y)
      (pair (readings (graph cs) a b X Y) (readings (graph ds) a b X Y)) := by
  have f := PolynomialPrimitiveBuilder.represented (add C D) (merge cs ds) ab s
  have g := PolynomialPrimitiveBuilder.represented C cs ab s
  have h := PolynomialPrimitiveBuilder.represented D ds ab s
  have a := observed (add C D) (merge cs ds) ab s
  have b := PiecewiseMesh.supply.mpr ⟨(observed C cs ab s).1,(observed D ds ab s).1⟩
  exact NamedGraph.trans b (NamedGraph.trans a.1 f (represented_names C D cs ds ab s))
    (DirectedWindowCalculus.pair_agree ⟨g.2,g.1⟩ ⟨h.2,h.1⟩)

#print axioms represented_names
#print axioms represented
#print axioms divide_add
#print axioms distribute_value
#print axioms add_zero
#print axioms neg_same
#print axioms tail_add
#print axioms eval_add
#print axioms primitive_add
#print axioms increment_add
#print axioms rational
end PolynomialIntegralLinearity
