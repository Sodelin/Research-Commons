import SpikeTariff
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
variable {s : Value}

theorem slideWidth (x y z : Value) :
    Same (width (add x z) (add y z)) (width x y) := by
  have h : Same (width z z) (atom 0) := by
    unfold Same
    rw [numerator]
    change (z.v*z.d-z.v*z.d)*1=0*_
    rw [diag,zeroTimes,zeroTimes]
  rw [joined]
  have e := carryAdd (show Same (width x y) (width x y) from rfl) h
  rw [symV (width x y) (atom 0),ze] at e
  exact e

theorem exchange_credit (pa : lt p a) (B : Point) :
    ∃ t b, B.L t ∧ B.U b ∧ le (width a b) (width p t) := by
  have h := mulPos p.pos a.pos
  have s : Sep (p.d*a.d) p a := by
    have q := scale h (show 1≤a.v*p.d-p.v*a.d from (gap _ _).mp pa)
    rw [timesComm _ 1,Int.one_mul] at q
    exact q
  obtain ⟨_,t,b,l,r,d,_⟩ := ClosureTag.exists_estimate B h
  have z : le (add b p) (add t a) := by
    apply order
    intro g
    apply d
    apply (shiftSep t b p _).mp
    rw [symV t p]
    have f := (shiftSep p a t _).mpr s
    rw [symV a t] at f
    exact CutMesh.right h (weak g) f
  have e := slideWidth a b p
  rw [symV a p] at e
  exact ⟨t,b,l,r,transV (asle e.symm)
    (transV (rank (refl _) z) (asle (slideWidth p t a)))⟩

theorem scale_gap (hk : 0<k) (w : le (width a b) (width p t)) :
    le (area a b (unit hk)) (area p t (unit hk)) := by
  have e := scale hk w
  rw [numerator a b,numerator p t] at e
  change k*(delta b a*(t.d*p.d)) ≤ k*(delta t p*(b.d*a.d)) at e
  dsimp only [le,area,unit]
  rw [timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul]
  simp only [slide,timesComm,SignedOrderCore.switch,Int.one_mul] at e ⊢
  exact e

theorem fee (hk : 0<k) (ab : lt a b) (f : ¬Sep k x y) :
    le (area x y (width a b)) (area a b (unit hk)) := by
  have e := scale (mulPos ((gap _ _).mp ab) (mulPos b.pos a.pos)) (weak ((affordable hk).mpr f))
  rw [numerator x y] at e
  change (delta b a*(b.d*a.d))*(delta y x*k) ≤ (delta b a*(b.d*a.d))*(1*(y.d*x.d)) at e
  unfold le area
  dsimp only [unit]
  rw [numerator]
  change delta y x * delta b a * (b.d*a.d * k) ≤ delta b a * 1 * (y.d*x.d * (b.d*a.d))
  simp only [slide,timesComm,SignedOrderCore.switch,Int.one_mul] at e ⊢
  exact e

-- The strict slack between the stored credit p and the current low
-- lets a rational credit t remain strictly below the current high.
theorem spend (hk : 0<k) (f : Fine k X Y)
    (e : ¬less B A) (h : A.L p) (q : Value) :
    ∃ t d, B.L t ∧ rect X Y A B d ∧ le d (area (add p q) (add q t) (unit hk)) := by
  obtain ⟨a,pa,l⟩ := A.core.left p h
  obtain ⟨t,b,r,u,g⟩ := exchange_credit pa B
  obtain ⟨z,az,fz⟩ := A.core.left a l
  have al := (B.core.locate a z az).resolve_right (fun m => e ⟨z,m,fz⟩)
  have ab := CutAudit.separated B.core al u
  obtain ⟨x,y,c,d,m⟩ := f
  have v := slideWidth p t q
  rw [symV t q] at v
  exact ⟨t,_,r,⟨x,y,a,b,c,d,l,u,rfl⟩,
    transV (fee hk ab m) (scale_gap hk (transV g (asle v.symm)))⟩

#print axioms slideWidth
#print axioms exchange_credit
#print axioms scale_gap
#print axioms fee
#print axioms spend
end Stair
end Twin
end Spike.Stack
