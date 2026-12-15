import FlexibleMeshBudget1725
import RationalPowerTagObstruction1645
set_option autoImplicit false
namespace FlexibleTagStrictness
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le area)
open CutAudit (lt)
open AdjacentSplice (Same Sat)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep mid)
open Spike.Stack (transV both)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)

def H : Graph := fun _ v=>Same v (atom 1)
def G : Graph := DenseRationalSquareObstruction.graph (atom 1)
def f (x : Value) := x

theorem geometry : CofinalMeshBudget.Geometry f (atom 1) (atom 4) :=
  ⟨⟨fun _ _ _ e _=>e,fun _ _ _ e _=>e⟩,fun j hj=>⟨j,hj,fun _ _ _ _ _ e=>e⟩⟩

private theorem one_no_tag : ∀ u, ¬Sat G (atom 1) u := by
  rintro u ⟨q,w,g,e,_⟩
  have C : Same (CubicTiltFTC.cube (atom 1)) q := e.symm
  exact RationalPowerTagObstruction.no_cube_tag _ _ g.1 C

private theorem width_small (k : Int) (hk : 0<k) :
    ∃ y, lt (atom 1) y ∧ le y (atom 4) ∧ ¬Sep k (atom 1) y := by
  have hplus : 0<k+1 := weakStrict (weak hk) (show k<k+1 from refl _)
  let y : Value := ⟨k+2,k+1,hplus⟩
  have a : k+2=(k+1)+1 := (asc k 1 1).symm
  refine ⟨y,?_ ,?_ ,?_⟩
  · change (1:Int)*(k+1)<(k+2)*1
    rw [Int.one_mul,timesComm (k+2) 1,Int.one_mul,a]
    exact (show k+1 < (k+1)+1 from refl _)
  · change (k+2)*1≤4*(k+1)
    rw [timesComm (k+2) 1,Int.one_mul,a]
    have D : 1≤k+1 := by
      have H := orderJoin (weak hk) (refl (1:Int))
      rw [comm 0,Int.add_zero] at H
      exact H
    have E : (k+1)+1≤(k+1)+(k+1) := orderJoin (refl _) D
    have F := rightScale hplus (show (2:Int)≤4 from by decide)
    have S : 2*(k+1)=(k+1)+(k+1) := by
      rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
    exact tri E (S ▸ F)
  · change ¬(1*(k+1)≤k*((k+2)*1-1*(k+1)))
    rw [Int.one_mul,timesComm (k+2) 1,Int.one_mul,a]
    have e : (k+1)+1-(k+1)=1 := by
      rw [Int.sub_eq_add_neg,comm (k+1) 1,asc,inverse,Int.add_zero]
    rw [e,timesComm k 1,Int.one_mul]
    exact fun h=>noLt h (show k<k+1 from refl _)

theorem no_exact_image (k : Int) (hk : 0<k) (M : Value) :
    ¬ MonotoneMeshBudget.Local f H G (atom 1) (atom 4) k M := by
  intro e
  obtain ⟨y,ltY,yB,small⟩ := width_small k hk
  obtain ⟨u,U,_,_⟩ := e (atom 1) y (atom 1) (atom 1)
    (refl _) yB ltY small (refl _) (weak ltY) rfl
  exact one_no_tag u U

private theorem dense_target : Dense G (atom 1) (atom 4) :=
  RationalPowerTagObstruction.positive_dense _ _ _ (refl _) (by change (1:Int)<4; decide)

private theorem density (a b : Value) (_h : lt a b) : Dense H a b := by
  intro t p q at' tb pt tq
  exact ⟨t,atom 1,at',tb,pt,tq,rfl⟩

private theorem area_nonneg (x y M : Value) (h : lt x y) (z : 0≤M.v) :
    le (atom 0) (area x y M) := by
  dsimp only [le,area,atom,AdjacentSplice.delta]
  rw [zeroTimes,timesComm _ 1,Int.one_mul]
  exact Int.mul_nonneg (weak ((gap _ _).mp h)) z

theorem flexible (k : Int) (M : Value) (N : 0≤M.v) :
    FlexibleMeshBudget.Local f H G (atom 1) (atom 4) k M := by
  intro x y t v ax yb xy _ xt ty hv
  let u := mid x y
  have w : Sep (x.d*y.d) x y := by
    have P := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp xy)
    rw [timesComm _ 1,Int.one_mul] at P
    exact P
  have midP := RelationalTail.halve w
  have j := mulPos (positive 1) (mulPos x.pos y.pos)
  have xu := RelationalTail.pos j midP.1
  have uy := RelationalTail.pos j midP.2
  obtain ⟨z,o,_,_,xz,zy,h⟩ := dense_target u x y (transV ax (weak xu)) (transV (weak uy) yb) xu uy
  have K := GaugeReplay.carryArea (x:=x) (y:=y) rfl rfl (AdjacentSplice.same_trans hv h.2.symm)
  have P := both (show le (area x y o) (area x y o) from refl _) (area_nonneg _ _ _ xy N)
  have Q := both (show le (area x y v) (area x y v) from refl _) (area_nonneg _ _ _ xy N)
  rw [Spike.Stack.symV (area x y o) (atom 0),Spike.Stack.ze] at P
  rw [Spike.Stack.symV (area x y v) (atom 0),Spike.Stack.ze] at Q
  exact ⟨z,o,weak xz,weak zy,⟨z,o,h,rfl,rfl⟩,
    GaugeReplay.carryLe K.symm rfl P,GaugeReplay.carryLe K rfl Q⟩

theorem exact_integral :
    Integrates H (atom 1) (atom 4) ∧ Agree (ordinary H (atom 1) (atom 4)) (ordinary G (atom 1) (atom 4)) := by
  have h : lt (atom 1) (atom 4) := by change (1:Int)<4; decide
  apply FlexibleMeshBudget.recover geometry _ h (OrdinaryTag.supply.mpr ⟨h,density _ _ h⟩)
    (DenseConstantIntegral.integrates h dense_target (fun _ _ e=>e.2))
  intro m hm
  exact ⟨1,by decide,flexible _ _ (by change (0:Int)≤1; decide)⟩

#print axioms no_exact_image
#print axioms flexible
#print axioms exact_integral
end FlexibleTagStrictness
