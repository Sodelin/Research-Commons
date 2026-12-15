import PolynomialIntegralLinearity
set_option autoImplicit false
namespace PolynomialIntegralScalar
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (Near atom)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open FiniteHornerModulus (eval)
open PolynomialPrimitiveBuilder (divide_degree tail primitive graph)
open PolynomialIntegralLinearity (prim delta name)
open CutHost (Point)
open CutAudit (lt)
open RealWindow (Span readings)
open NamedGraph (Agree)
open RationalCancellationTransfer (image)
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open PrimitiveIncrement (difference)
open CalibrationCharacterization (Ready)
variable {a b : Value}

def coefficients (k : Value) (cs : List Value) : List Value := cs.map (fun c=>mul c k)

private theorem carry_mul {u v : Value} (x : Value) (h : Same u v) :
    Same (mul x u) (mul x v) := by
  dsimp only [Same,mul]
  have q := congrArg (fun z : Int=>x.v*x.d*z) (show u.v*v.d=v.v*u.d from h)
  simp only [slide,timesComm,switch] at q ⊢
  exact q


private theorem divide_mul (i : Nat) (x k : Value) :
    Same (divide_degree i (mul x k)) (mul (divide_degree i x) k) := by
  dsimp only [Same,divide_degree,mul]
  rw [slide x.d,slide x.d,timesComm (Int.ofNat (i+1)) k.d]

private theorem zero_mul (x : Value) : Same (atom 0) (mul (atom 0) x) := by
  dsimp only [Same,mul,atom]
  rw [zeroTimes,zeroTimes,zeroTimes]

private theorem horner_scale (x f c k : Value) :
    Same (add (mul x (mul f k)) (mul c k)) (mul (add (mul x f) c) k) := by
  dsimp only [Same,add,AdjacentSplice.plus,mul]
  conv =>
    lhs
    simp only [timesComm,slide,switch,distribute,distributeLeft]
  conv =>
    rhs
    simp only [timesComm,slide,switch,distribute,distributeLeft]

theorem eval_scale (x k : Value) (cs : List Value) :
    Same (eval x (coefficients k cs)) (mul (eval x cs) k) := by
  induction cs with
  | nil => exact zero_mul k
  | cons c cs ih =>
    exact same_trans (GaugeReplay.carryAdd (carry_mul x ih) rfl) (horner_scale x (eval x cs) c k)

theorem tail_scale (x k : Value) (i : Nat) (cs : List Value) :
    Same (eval x (tail i (coefficients k cs))) (mul (eval x (tail i cs)) k) := by
  induction cs generalizing i with
  | nil => exact zero_mul k
  | cons c cs ih =>
    exact same_trans (GaugeReplay.carryAdd (carry_mul x (ih (i+1))) (divide_mul i c k))
      (horner_scale x (eval x (tail (i+1) cs)) (divide_degree i c) k)

theorem primitive_scale (x k C : Value) (cs : List Value) :
    Same (prim (mul C k) (coefficients k cs) x) (mul (prim C cs x) k) :=
  same_trans (GaugeReplay.carryAdd (carry_mul x (tail_scale x k 0 cs)) rfl)
    (horner_scale x (eval x (tail 0 cs)) C k)

private theorem neg_same {x y : Value} (e : Same x y) : Same (OrientedCut.neg x) (OrientedCut.neg y) := by
  dsimp only [Same,OrientedCut.neg] at e ⊢
  rw [timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,timesComm y.d x.v,timesComm x.d y.v,e]

private theorem diff_scale (x y k : Value) :
    Same (add (mul y k) (OrientedCut.neg (mul x k))) (mul (add y (OrientedCut.neg x)) k) := by
  dsimp only [Same,add,AdjacentSplice.plus,mul,OrientedCut.neg]
  conv =>
    lhs
    simp only [timesComm,slide,switch,distribute,distributeLeft,timesNeg]
  conv =>
    rhs
    simp only [timesComm,slide,switch,distribute,distributeLeft,timesNeg]

theorem increment_scale (x y k C : Value) (cs : List Value) :
    Same (delta (mul C k) (coefficients k cs) x y) (mul (delta C cs x y) k) :=
  same_trans (GaugeReplay.carryAdd (primitive_scale y k C cs) (neg_same (primitive_scale x k C cs)))
    (diff_scale (prim C cs x) (prim C cs y) k)

def mapped (k : Value) (F : Family) : Family :=
  fun n z=>∃ x,F n x ∧ z=mul x k

theorem map_late {k : Value} {F : Family} {n : Nat} {v : Value} :
    Late (mapped k F) n v ↔ ∃ x,Late F n x ∧ v=mul x k := by
  constructor
  · rintro ⟨i,ni,x,p,rfl⟩
    exact ⟨x,⟨i,ni,p⟩,rfl⟩
  · rintro ⟨x,⟨i,ni,p⟩,rfl⟩
    exact ⟨i,ni,x,p,rfl⟩

theorem map_agree (k : Value) {F H : Family} (e : Agree F H) :
    Agree (mapped k F) (mapped k H) := by
  have h {F H : Family} (e : Agree F H) : RelationalTail.Below (mapped k F) (mapped k H) := by
    intro j hj
    obtain ⟨r,m⟩ := FiniteScalarModulus.scalar k j hj
    obtain ⟨n,p⟩ := NamedContinuity.close_of_agree e (positive r)
    refine ⟨n,?_⟩
    intro x y hx hy
    obtain ⟨u,hu,rfl⟩ := map_late.mp hx
    obtain ⟨v,hv,rfl⟩ := map_late.mp hy
    exact (m u v (p u v hu hv)).2
  exact ⟨h e,h ⟨e.2,e.1⟩⟩

theorem map_ready (k : Value) {F : Family} (p : Ready F) : Ready (mapped k F) :=
  ⟨fun n=>let ⟨x,h⟩ := p.1 n;⟨mul x k,map_late.mpr ⟨x,h,rfl⟩⟩,(map_agree k ⟨p.2,p.2⟩).1⟩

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


theorem represented_names (k C : Value) (cs : List Value) (ab : lt a b)
    {X Y : Point} (s : Span a b X Y) :
    Agree (name a b (mul C k) (coefficients k cs) X Y) (mapped k (name a b C cs X Y)) := by
  have f := observed (mul C k) (coefficients k cs) ab s
  have g := map_ready k (observed C cs ab s)
  apply (RelationalTail.same_iff f.1 g.1 f.2 g.2).mpr
  apply JoinAudit.exact_enough f.1 g.1 f.2 g.2
  intro n
  have d := PolynomialPrimitiveBuilder.dense (a:=a) (b:=b) cs
  obtain ⟨x,y,_,_,ax,xy,yb,l,r,_,_⟩ := RealWindow.edges d s n
  have xx := NamedWindowTransfer.from_late l ⟨ax,Spike.Stack.transV (weak xy) yb⟩
  have yy := NamedWindowTransfer.from_late r ⟨Spike.Stack.transV ax (weak xy),yb⟩
  have z (C : Value) (cs : List Value) : Late (name a b C cs X Y) n (delta C cs x y) :=
    (RationalCancellationTransfer.difference_late (prim C cs)).mp
      ⟨n,Nat.le_refl _,x,y,xx,yy,rfl⟩
  exact ⟨_,_,z _ _,map_late.mpr ⟨_,z C cs,rfl⟩,increment_scale x y k C cs⟩

theorem represented (k C : Value) (cs : List Value) (ab : lt a b)
    {X Y : Point} (s : Span a b X Y) :
    Agree (readings (graph (coefficients k cs)) a b X Y)
      (mapped k (readings (graph cs) a b X Y)) := by
  have f := PolynomialPrimitiveBuilder.represented (mul C k) (coefficients k cs) ab s
  have g := PolynomialPrimitiveBuilder.represented C cs ab s
  have a := observed (mul C k) (coefficients k cs) ab s
  have b := map_ready k (observed C cs ab s)
  exact NamedGraph.trans b.1 (NamedGraph.trans a.1 f (represented_names k C cs ab s))
    (map_agree k ⟨g.2,g.1⟩)

#print axioms eval_scale
#print axioms tail_scale
#print axioms primitive_scale
#print axioms increment_scale
#print axioms map_agree
#print axioms represented_names
#print axioms represented
end PolynomialIntegralScalar
