import LogPositivity0335
set_option autoImplicit false
namespace CoefficientPole.LogHeightBracket0335
open ModulusZone (Value)
open RelationalTail (Lower Upper Late Sep)
open MovingWindow (atom)
open RationalProgram (inv)
open EndpointMotion (add)
open CutAudit (lt)
open WindowSlope (area)
open SignedOrderCore (positive weak mulPos)
open LogPositivity0335 (interval)

private theorem gap {a b : Value} (H : lt a b) : Sep (a.d*b.d) a b := by
  have P : 1≤b.v*a.d-a.v*b.d := (SignedOrderCore.gap _ _).mp H
  simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt (mulPos a.pos b.pos))

theorem lower {a b z : Value} (A : 0<a.v) (P : lt z (area a b (inv b))) :
    Lower (interval a b) z := by
  let w := area a b (inv b)
  have Q := mulPos z.pos w.pos
  exact ⟨z.d*w.d,Q,0,fun x X => CutMesh.right Q (LogPositivity0335.bounds A X).1 (gap P)⟩

theorem upper {a b z : Value} (A : 0<a.v) (P : lt (area a b (inv a)) z) :
    Upper (interval a b) z := by
  let w := area a b (inv a)
  have Q := mulPos w.pos z.pos
  exact ⟨w.d*z.d,Q,0,fun x X => CutMesh.left Q (LogPositivity0335.bounds A X).2 (gap P)⟩

def leftEndpoint : Value := ⟨3,2,positive 1⟩

/-- The reciprocal integral reaches height one between 3/2 and 8.
    Exact rational rectangles already give a strict bracket. -/
theorem unitBracket :
    Upper (interval (atom 1) leftEndpoint) (atom 1) ∧
      Lower (interval (atom 1) (atom 8)) (atom 1) := by
  have P : 0<(atom 1).v := by decide
  have P2 : 0<(atom 2).v := by decide
  have P4 : 0<(atom 4).v := by decide
  have O12 : lt (atom 1) (atom 2) := by decide
  have O24 : lt (atom 2) (atom 4) := by decide
  have O48 : lt (atom 4) (atom 8) := by decide
  have O14 : lt (atom 1) (atom 4) := by decide
  let r : Value := ⟨3,8,positive 7⟩
  have L12 : Lower (interval (atom 1) (atom 2)) r := lower P (by decide)
  have L24 : Lower (interval (atom 2) (atom 4)) r := lower P2 (by decide)
  have L48 : Lower (interval (atom 4) (atom 8)) r := lower P4 (by decide)
  let t : Value := ⟨7,10,positive 9⟩
  have L14 : Lower (interval (atom 1) (atom 4)) t :=
    (((LogPositivity0335.cocycle P O12 O24).2 t).1).mpr ⟨r,r,L12,L24,by change lt t (add r r); decide⟩
  exact ⟨upper P (by decide),
    (((LogPositivity0335.cocycle P O14 O48).2 (atom 1)).1).mpr ⟨t,r,L14,L48,by change lt (atom 1) (add t r); decide⟩⟩

#print axioms lower
#print axioms upper
#print axioms unitBracket
end CoefficientPole.LogHeightBracket0335

