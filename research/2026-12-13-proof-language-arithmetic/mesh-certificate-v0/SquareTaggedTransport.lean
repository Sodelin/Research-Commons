import StrictSquareWindow1600
import SquareTiltFTC
import AffineSaturatedTransport
import LengthWeightedGrid
set_option autoImplicit false
namespace SquareTaggedTransport
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open RationalSquareObstruction (squarePulled)
open AdjacentSplice (Same Sat delta same_trans)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom Near)
open RelationalTail (Sep Supply)
open EndpointMotion (add)
open RealLinear (mul)
open OrdinaryTag (Sum ordinary)
open Spike.Stack (both exchange transV)
variable {x y z t v M : Value} {G : Graph} {j k : Int}

def sq (x : Value) := mul x x

private theorem coord_pos (p : le (atom 1) x) : 0<x.v := by
  change 1*x.d ≤ x.v*1 at p
  rw [Int.one_mul,timesComm x.v 1,Int.one_mul] at p
  exact tri x.pos p

private theorem coord_cap (p : le x (atom 2)) : x.v≤2*x.d := by
  change x.v*1≤2*x.d at p
  rw [timesComm x.v 1,Int.one_mul] at p
  exact p

theorem square_le (hx : le (atom 1) x) (p : le x y) : le (sq x) (sq y) :=
  order (fun bad=>by
    by_cases q : x.v*y.d<y.v*x.d
    · exact noLt (weak (StrictSquareWindow.strictly_increasing (coord_pos hx) q)) bad
    · have e := anti p (order q)
      have f := QuadraticTiltFTC.cm (show Same x y from e) x
      have g := QuadraticTiltFTC.cm (show Same x y from e) y
      have m (a b : Value) : mul a b = mul b a := by
        dsimp only [mul]; congr 1 <;> exact timesComm _ _
      rw [m y x] at f
      exact noLt (Spike.Stack.asle (same_trans f g)) bad)

private theorem factor (a b : Int) : (a-b)*(b+a)=a*a-b*b := by
  rw [subTimes,distribute,distribute,comm (b*b),timesComm b a,
    Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
  rfl

theorem fine_four (hj : 0<j) (xy : lt x y) (xb : le x (atom 2)) (yb : le y (atom 2)) :
    Sep j (sq x) (sq y) → Sep (4*j) x y := by
  let D := x.d*y.d
  let N := y.v*x.d-x.v*y.d
  let S := x.v*y.d+y.v*x.d
  intro h
  have H : D*D≤j*(N*S) := by
    change (x.d*x.d)*(y.d*y.d) ≤ j*((y.v*y.v)*(x.d*x.d)-(x.v*x.v)*(y.d*y.d)) at h
    change D*D≤j*(N*S)
    unfold D N S
    rw [Spike.Stack.mix x.d x.d y.d y.d,Spike.Stack.mix y.v y.v x.d x.d,
      Spike.Stack.mix x.v x.v y.d y.d,←factor] at h
    exact h
  have C : S ≤ 4*D := by
    have a := rightScale y.pos (coord_cap xb)
    have b := rightScale x.pos (coord_cap yb)
    have c := orderJoin a b
    rw [slide 2 x.d,slide 2 y.d,timesComm y.d x.d,←distributeLeft,
      show (2:Int)+2=4 from rfl] at c
    exact c
  have dn : 0<N := (gap _ _).mp xy
  have T := tri H (scale hj (scale dn C))
  change D≤(4*j)*N
  apply unscale (mulPos x.pos y.pos : 0<D)
  have E : j*(N*(4*D)) = D*((4*j)*N) := by
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]
  exact E ▸ T

def LocalError (G : Graph) (k : Int) (M : Value) :=
  ∀ x y t u w, le (atom 1) x → le y (atom 2) → lt x y → (¬Sep k x y) →
    le x t → le t y → G (sq t) u → Same w (mul u (add t t)) →
    le (area x y w) (add (area (sq x) (sq y) u) (area x y M)) ∧
    le (area (sq x) (sq y) u) (add (area x y w) (area x y M))

theorem map_with_error (hj : 0<j) (jk : 4*j≤k) (bound : LocalError (Sat G) k M)
    (m : Sum (squarePulled G) k x y v) (ax : le (atom 1) x) (yb : le y (atom 2)) :
    ∃ w,Sum (Sat G) j (sq x) (sq y) w ∧
      le v (add w (area x y M)) ∧ le w (add v (area x y M)) := by
  have hk : 0<k := tri (mulPos (by decide : (0:Int)<4) hj) jk
  induction m with
  | @leaf x y t w xy fine xt ty g =>
    obtain ⟨z,u,h,e,s⟩ := g
    have tag : Sat G (sq t) u := ⟨z,u,h,e.symm,rfl⟩
    have at' := transV ax xt
    have ay := transV at' ty
    have xb := transV xt (transV ty yb)
    have t := bound x y t u w ax yb xy fine xt ty tag s
    exact ⟨_,.leaf (StrictSquareWindow.strictly_increasing (coord_pos ax) xy)
      (fun h=>(FiniteModulusSum.monotone (mulPos (by decide : (0:Int)<4) hj) jk
        (show Near k x y from ⟨fine,fun b=>noLt (weak xy) (RelationalTail.pos hk b)⟩)).1 (fine_four hj xy xb yb h))
      (square_le ax xt) (square_le at' ty) tag,t.1,t.2⟩
  | join p q L R =>
    obtain ⟨u,l,al,bl⟩ := L ax (transV (weak (OrdinaryTag.positive_span q)) yb)
    obtain ⟨w,r,ar,br⟩ := R (transV ax (weak (OrdinaryTag.positive_span p))) yb
    have a := both al ar
    have b := both bl br
    rw [exchange] at a b
    exact ⟨_,.join l r,
      GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) a,
      GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) b⟩

theorem map_actual (hj : 0<j) (jk : 4*j≤k) (bound : LocalError (Sat G) k M)
    (m : Sum (squarePulled G) k x y v) (ax : le (atom 1) x) (yb : le y (atom 2)) :
    ∃ w,Sum G j (sq x) (sq y) w ∧
      le v (add w (area x y M)) ∧ le w (add v (area x y M)) := by
  obtain ⟨u,p,a,b⟩ := map_with_error hj jk bound m ax yb
  obtain ⟨w,q,e⟩ := AffineSaturatedTransport.strip p
  exact ⟨w,q,GaugeReplay.carryLe rfl (GaugeReplay.carryAdd e rfl) a,GaugeReplay.carryLe e rfl b⟩

theorem source_supply (d : Dense (squarePulled G) (atom 1) (atom 2)) :
    Supply (ordinary (squarePulled G) (atom 1) (atom 2)) :=
  OrdinaryTag.supply.mpr ⟨(by change (1:Int)<2; decide),d⟩

#print axioms square_le
#print axioms fine_four
#print axioms map_with_error
#print axioms map_actual
#print axioms source_supply
end SquareTaggedTransport
