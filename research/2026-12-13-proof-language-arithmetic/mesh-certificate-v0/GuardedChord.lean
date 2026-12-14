import PrimitiveChord
set_option autoImplicit false
namespace GuardedChord
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul)
open SegmentFTC (Field Hits along weight proj)
open SegmentMesh (coord plus)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Lower Upper Late Sep)
open CutAudit (lt)
open WindowSlope (le)
open StepMesh (Grid)
open MixedMesh (base stage)
open RationalDensity (Uniform)
open RateGate (Ready)
open EndpointMotion (add)
open MovingWindow (Near)
open PiecewiseMesh (pair)
open AdjacentSplice (Same)
variable {a b c t x y : Value} {z w u v j : Vector} {s k : Int} {i : Bool} {n : Nat}


open OrientedCut (neg)
open AdjacentSplice (same_trans)
open SegmentFTC (diffV cell)
open PlanarAlgebra (R I A B D pack)
open SeamSpike (aug Bounded)
open FreeSeam (Block glue)
open GaugeReplay (carryAdd)

open PolygonMesh (Path ordered aligned Smooth)
open WindowSlope (area)
open GaugeLedger (unit telescope)
open GaugeReplay (carryLe)
open AdjacentSplice (delta)
variable {l r o q : Value} {j' : Int} {P : Path a b z w} {H : Vector → Value}

open PlanarAlgebra (norm zero quotient unique solution)
open PrimitiveChord (gapV Local Receipt)
open RationalAnchor (At)
open MovingWindow (atom)
variable {N M : Vector → Vector}

private theorem commute (s : Int) (h t : Vector) : mul s h t=mul s t h := by
  have e : R s (A h) (B h) (A t) (B t)=R s (A t) (B t) (A h) (B h) := by
    unfold R
    rw [timesComm (A h),slide,slide s (B t),timesComm (B h)]
  have f : I (A h) (B h) (A t) (B t)=I (A t) (B t) (A h) (B h) := by
    unfold I
    rw [comm,timesComm (A h),timesComm (B h)]
  have d := timesComm (D h) (D t)
  have pack_eq {a b c e f g : Int} {p : 0<c} {q : 0<g} (u : a=e) (v : b=f) (w : c=g) :
      pack a b c p=pack e f g q := by cases u; cases v; cases w;rfl
  exact pack_eq e f d



-- The fallback only totalizes syntax. Each actual location in the
-- certificate must supply an invertibility witness.
def value (s : Int) (N M : Vector → Vector) (z : Vector) :=
  if h : norm s (M z) ≠ 0 then quotient s (M z) (N z) h else zero

def Respects (N : Vector → Vector) := ∀ u v, EqV u v → EqV (N u) (N v)
def safe (s : Int) (M : Vector → Vector) (z : Vector) := norm s (M z) ≠ 0

theorem solves (N : Vector → Vector) (h : safe s M z) :
    EqV (mul s (M z) (value s N M z)) (N z) := by
  unfold safe at h
  unfold value
  rw [dif_pos h]
  exact solution h _

theorem code (n : Respects N) (m : Respects M) (hz : safe s M z) (hw : safe s M w) (e : EqV z w) :
    EqV (value s N M z) (value s N M w) := by
  have d := SegmentFTC.carry s (value s N M w) (m _ _ e)
  rw [commute s (value s N M w),commute s (value s N M w)] at d
  have g := solves N hw
  have q := n _ _ e
  exact unique hz (solves N hz) ⟨same_trans d.1 (same_trans g.1 q.1.symm),
    same_trans d.2 (same_trans g.2 q.2.symm)⟩

def recover (s : Int) (i : Bool) (N M : Vector → Vector) :=
  fun z => coord i (value s N M z)

theorem coherent (i : Bool) (n : Respects N) (m : Respects M) (hz : safe s M z)
    (hw : safe s M w) (e : EqV z w) : Same (recover s i N M z) (recover s i N M w) := by
  cases i
  · exact (code n m hz hw e).2
  exact (code n m hz hw e).1

def Check (s : Int) (i : Bool) (N M : Vector → Vector) :
    {a b : Value} → {z w : Vector} → Path a b z w → Prop
  | a,b,_,_,.edge _ F p v => (∀ t, le a t → le t b → safe s M (along p v t)) ∧
      Local s i (recover s i N M) a b F p v
  | _,_,_,_,.join P Q _ => Check s i N M P ∧ Check s i N M Q

theorem compile (n : Respects N) (m : Respects M) (f : Check s i N M P) :
    safe s M z ∧ safe s M w ∧ Receipt s i (recover s i N M) P := by
  induction P with
  | edge ab F p v =>
    exact ⟨f.1 _ (refl _) (weak ab),f.1 _ (weak ab) (refl _),f.2⟩
  | join P Q e l r =>
    obtain ⟨a,b,p⟩ := l f.1
    obtain ⟨c,d,q⟩ := r f.2
    exact ⟨a,d,p,q,coherent i n m b c e⟩

theorem endpoint (n : Respects N) (m : Respects M) (f : Check s i N M P)
    (c : Cauchy (PolygonChord.sums s i P)) :
    At (PolygonChord.sums s i P) (gapV (recover s i N M) z w) :=
  PrimitiveChord.endpoint (compile n m f).2.2 c

theorem closed (n : Respects N) (m : Respects M) (f : Check s i N M P)
    (c : Cauchy (PolygonChord.sums s i P)) (e : EqV z w) :
    At (PolygonChord.sums s i P) (atom 0) := by
  obtain ⟨hz,hw,_⟩ := compile n m f
  have eq := coherent i n m hz hw e
  have zeroGap {x y : Value} (h : Same x y) : Same (add y (neg x)) (atom 0) := by
    apply same_trans (carryAdd (show Same y x from h.symm) (y:=neg x) (b:=neg x) rfl)
    dsimp only [Same,atom,add,AdjacentSplice.plus,OrientedCut.neg]
    rw [timesComm (-x.v),timesNeg,timesComm x.d x.v,inverse,zeroTimes,zeroTimes]
  have g := zeroGap eq
  intro p
  have t := endpoint n m f c p
  constructor
  · exact t.1.trans ⟨fun h => GaugeReplay.carryLt rfl g h,fun h => GaugeReplay.carryLt rfl g.symm h⟩
  exact t.2.trans ⟨fun h => GaugeReplay.carryLt g rfl h,fun h => GaugeReplay.carryLt g.symm rfl h⟩

#print axioms solves
#print axioms code
#print axioms coherent
#print axioms compile
#print axioms endpoint
#print axioms closed
end GuardedChord
