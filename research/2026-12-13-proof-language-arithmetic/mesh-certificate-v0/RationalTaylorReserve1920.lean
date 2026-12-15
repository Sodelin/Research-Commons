import GeneratedGridSigns1915
import CircleRefine
set_option autoImplicit false
namespace RationalTaylorReserve
open ModulusZone (Value)
open WindowSlope (le)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd)
open CircleChart (trans both)
open SignedOrderCore PairArithmetic

def scaled (i : Int) (r : Value) : Value := ⟨i*r.v,r.d,r.pos⟩

private theorem add_scaled (i j : Int) (r : Value) :
    Same (add (scaled i r) (scaled j r)) (scaled (i+j) r) := by
  change ((i*r.v)*r.d + (j*r.v)*r.d)*r.d = ((i+j)*r.v)*(r.d*r.d)
  rw [←distributeLeft,←distributeLeft,slide]

private theorem weakSame {x y : Value} (E : Same x y) : le x y := by
  unfold Same at E
  unfold le
  rw [E]
  exact refl _

private theorem reverse {x y : Value} (E : le x y) : le (neg y) (neg x) := by
  change (-y.v)*x.d ≤ (-x.v)*y.d
  rw [timesComm (-y.v),timesComm (-x.v),timesNeg,timesNeg,
    timesComm x.d y.v,timesComm y.d x.v]
  exact negOrder E

private theorem neg_scaled (r : Value) (i : Int) : neg (scaled i r) = scaled (-i) r := by
  unfold OrientedCut.neg scaled
  rw [timesComm (-i) r.v,timesNeg,timesComm r.v i]

/-- Both Taylor readings may have unrelated positive denominator stocks.
    The support term is signed; the output margin is twice the error budget. -/
theorem readings {r c d em ep lo hi : Value}
    (C : le (scaled (-1) r) c ∧ le c (scaled 1 r))
    (Lm : le (scaled (-1) r) em ∧ le em (scaled 1 r))
    (Lp : le (scaled (-1) r) ep ∧ le ep (scaled 1 r))
    (E₁ : Same lo (add (add c (neg d)) em))
    (E₂ : Same hi (add (add c d) ep))
    (D : le (scaled 4 r) d ∨ le d (scaled (-4) r)) :
    (le lo (scaled (-2) r) ∧ le (scaled 2 r) hi) ∨
    (le hi (scaled (-2) r) ∧ le (scaled 2 r) lo) := by
  have up {x e y : Value} (xe : Same x (add (add c y) e))
      (Y : le y (scaled (-4) r)) (Q : le e (scaled 1 r)) : le x (scaled (-2) r) := by
    have k := trans (weakSame xe) (both (both C.2 Y) Q)
    have s := same_trans (carryAdd (add_scaled 1 (-4) r) (show Same (scaled 1 r) (scaled 1 r) from rfl))
      (add_scaled (1 + -4) 1 r)
    have e : (1 + (-4) + 1 : Int) = -2 := by decide
    rw [e] at s
    exact trans k (weakSame s)
  have down {x e y : Value} (xe : Same x (add (add c y) e))
      (Y : le (scaled 4 r) y) (Q : le (scaled (-1) r) e) : le (scaled 2 r) x := by
    have k := trans (both (both C.1 Y) Q) (weakSame xe.symm)
    have s := same_trans (carryAdd (add_scaled (-1) 4 r) (show Same (scaled (-1) r) (scaled (-1) r) from rfl))
      (add_scaled (-1 + 4) (-1) r)
    have e : ((-1) + 4 + (-1) : Int) = 2 := by decide
    rw [e] at s
    exact trans (weakSame s.symm) k
  rcases D with D|D
  · have H := reverse D
    rw [neg_scaled] at H
    exact .inl ⟨up E₁ H Lm.2,down E₂ D Lp.1⟩
  have H := reverse D
  rw [neg_scaled] at H
  exact .inr ⟨up E₂ D Lp.2,down E₁ H Lm.1⟩

private theorem positive_margin {r y : Value} (R : 0 < r.v) (H : le (scaled 2 r) y) :
    y.d ≤ r.d*y.v := by
  have P := mulPos (positive 1) R
  have z := rightScale y.pos (show 1≤2*r.v from P)
  rw [Int.one_mul] at z
  rw [timesComm r.d]
  exact tri z H

private theorem negative_margin {r y : Value} (R : 0 < r.v) (H : le y (scaled (-2) r)) :
    y.d ≤ r.d*(-y.v) := by
  have N := reverse H
  rw [neg_scaled] at N
  exact positive_margin (r:=r) (y:=neg y) R N

/-- Turn the off-grid Taylor certificate directly into a generated-grid
    endpoint zero or a leaf bracket. Coordinates are supplied, not searched. -/
theorem grid_event {a b x y r c d em ep : Value} {f : RationalProgram.Form}
    (Safe : RationalProgram.Safe a b f) (R : 0<r.v)
    (g : StepMesh.Grid (RationalProgram.need a b f r.d) a b)
    (X : PoleFixture.In a b x) (Y : PoleFixture.In a b y)
    (C : le (scaled (-1) r) c ∧ le c (scaled 1 r))
    (Lm : le (scaled (-1) r) em ∧ le em (scaled 1 r))
    (Lp : le (scaled (-1) r) ep ∧ le ep (scaled 1 r))
    (E₁ : Same (RationalProgram.eval f x) (add (add c (neg d)) em))
    (E₂ : Same (RationalProgram.eval f y) (add (add c d) ep))
    (D : le (scaled 4 r) d ∨ le d (scaled (-4) r)) :
    GeneratedGridSigns.leafEvent f g := by
  rcases readings C Lm Lp E₁ E₂ D with L|H
  · exact GeneratedGridSigns.bracket_or_zero Safe r.pos g X Y
      (negative_margin R L.1) (positive_margin R L.2)
  exact GeneratedGridSigns.bracket_or_zero Safe r.pos g Y X
    (negative_margin R H.1) (positive_margin R H.2)

#print axioms readings
#print axioms grid_event
end RationalTaylorReserve
