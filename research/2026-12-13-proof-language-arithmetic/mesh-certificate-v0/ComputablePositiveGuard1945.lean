import ComputedGuardBudget1940
import ExecutableStepMesh1945
import FiniteSquarefreeDecision1935
set_option autoImplicit false
namespace CoefficientPole.ComputablePositiveGuard
open ModulusZone (Value)
open WindowSlope (le)
open RationalProgram (Form Tree Safe verify widen effort tree Away)
open StepMesh (Grid)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support upper)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open ComputedGuardBudget (rowBound row_live row_bound)
open SquarefreeGuardTransfer (scalePower power_guard same_away)
open MovingWindow (atom)
open WindowOscillation (InWindow)

structure Receipt (a b : Value) (f : Form) where
  mesh : Tree
  checks : verify a b mesh (widen f) = true

def compileAt {a b : Value} {f : Form} {k : Int} (s : Grid k a b)
    (H : Safe a b f) (K : effort a b f ≤ k) : Receipt a b f :=
  ⟨tree s,(RationalProgram.compile H).2.2 k K s⟩

def denominatorForm (p : Row) : Form := QuotientPacket.expression (coefficients p)

def transferScale {p : Row} (B : Basis p.num) (a b : Value) (n : Int) : Int :=
  scalePower n B.rows.length * rowBound a b (upper B B.rows.length (Nat.le_refl _)).quotient

def reciprocal {p : Row} (B : Basis p.num) (a b : Value) (n : Int) : Form :=
  .recip (transferScale B a b n) (denominatorForm p)

theorem safe {p : Row} (B : Basis p.num) {a b : Value} {n : Int} (N : 0<n)
    (S : ∀ x, InWindow x a b → Away n (read (support B) x)) : Safe a b (reciprocal B a b n) := by
  let q := (upper B B.rows.length (Nat.le_refl _)).quotient
  have L := row_live a b q
  have K : 0<transferScale B a b n := by
    apply Int.mul_pos _ L
    apply (power_guard N (x:=atom 1) (.inl (by
      change (1:Int) ≤ n*1
      simpa only [Int.mul_one] using N)) B.rows.length).1
  refine ⟨QuotientPacket.safe _,K,fun x I=>?_⟩
  rw [denominatorForm,QuotientPacket.expression_eval]
  exact same_away K (MasonGuardPacket.readPacket p x).symm
    (MasonGuardPacket.guard B x B.rows.length (Nat.le_refl _) N L (S x I) (row_bound a b x q I))

def emit {p : Row} (B : Basis p.num) {a b : Value} {n : Int}
    (N : 0<n) (S : ∀ x, InWindow x a b → Away n (read (support B) x))
    {k : Int} (g : Grid k a b) (K : effort a b (reciprocal B a b n) ≤ k) :
    Receipt a b (reciprocal B a b n) :=
  compileAt g (safe B N S) K

def emitAutomatic {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b) {n : Int}
    (N : 0<n) (S : ∀ x, InWindow x a b → Away n (read (support B) x)) :
    Receipt a b (reciprocal B a b n) :=
  emit B N S (ExecutableStepMesh.build (effort a b (reciprocal B a b n)) a b ab) (Int.le_refl _)

def tryGivenBudget {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    (n : Int) (N : 0<n) : Option (Receipt a b (reciprocal B a b (2*n))) :=
  let f := MasonGridRoot.supportForm B
  let g := ExecutableStepMesh.build (RationalProgram.need a b f (2*n)) a b ab
  if H : FixedScaleGuardScan.test f n g = true then
    some (emitAutomatic B ab (Int.mul_pos (by decide) N) (fun x I=>
      same_away (Int.mul_pos (by decide) N) (MasonGridRoot.supportRecode B x)
        (FixedScaleGuardScan.accept (MasonGridRoot.supportSafe B a b) N g H x I)))
  else none

#print axioms emitAutomatic
#print axioms tryGivenBudget
#print axioms compileAt
#print axioms safe
#print axioms emit
end CoefficientPole.ComputablePositiveGuard
