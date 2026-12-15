import DistinctNamedBrackets2220
import CommonStockBracket2215
set_option autoImplicit false
namespace CoefficientPole.ThreeRootsOneBracket2225
open ModulusZone (Value)
open NamedGraph (constant Agree)
open NamedContinuity (Center)
open BernsteinLocalMargin2140 (namedImage rationalCenter)
open BernsteinConstantZero2200 (rational_named_zero)
open MovingWindow (atom)
open MasonGuardRational (read)
open ScannerAudit2205 (row)
open RelationalTail (Family Sep)
open CommonStockBracket2215

def p := row [-3,22,-48,32]
def q1 : Value := ⟨1,4,by decide⟩
def q2 : Value := ⟨1,2,by decide⟩
def q3 : Value := ⟨3,4,by decide⟩

def root (X : Family) := Center (atom 0) (atom 1) X ∧
    Agree (namedImage p (atom 0) (atom 1) X) (constant (atom 0))

theorem constant_sep {x y : Value} (k : Int) (K : 0<k) (S : Sep k x y) :
    ¬Agree (constant x) (constant y) := by
  intro H
  obtain ⟨n,T⟩ := H.2 k K
  exact T y x ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ S

theorem rationalRoot (q : Value) (I : PoleFixture.In (atom 0) (atom 1) q)
    (Z : (read p q).v = 0) : root (constant q) :=
  ⟨rationalCenter I,rational_named_zero p (atom 0) (atom 1) q I Z⟩

theorem threeNamed :
    root (constant q1) ∧ root (constant q2) ∧ root (constant q3) ∧
    ¬Agree (constant q1) (constant q2) ∧
    ¬Agree (constant q1) (constant q3) ∧
    ¬Agree (constant q2) (constant q3) := by
  exact ⟨rationalRoot q1 (by constructor <;> decide) (by decide),
    rationalRoot q2 (by constructor <;> decide) (by decide),
    rationalRoot q3 (by constructor <;> decide) (by decide),
    constant_sep 4 (by decide) (by unfold RelationalTail.Sep; decide),
    constant_sep 4 (by decide) (by unfold RelationalTail.Sep; decide),
    constant_sep 4 (by decide) (by unfold RelationalTail.Sep; decide)⟩

theorem endpointsStrict : (read p (atom 0)).v<0 ∧ 0<(read p (atom 1)).v := by decide

theorem counterexample :
    (read p (atom 0)).v<0 ∧ 0<(read p (atom 1)).v ∧
    ∃ X Y Z : Family, root X ∧ root Y ∧ root Z ∧
      ¬Agree X Y ∧ ¬Agree X Z ∧ ¬Agree Y Z :=
  ⟨endpointsStrict.1,endpointsStrict.2,constant q1,constant q2,constant q3,threeNamed⟩

def c := ofEndpoints (atom 0) (atom 1) (by decide)
def q := walk c (track (fun x => (read p x).v) c 4)
#eval (q.L,q.R,q.D,(read p (low q)).v,(read p (high q)).v)

theorem tracker_selects_first :
    (q.L,q.R,q.D)=(3,4,16) ∧ (read p (high q)).v=0 := by decide
#print axioms tracker_selects_first
#print axioms threeNamed
#print axioms counterexample
end CoefficientPole.ThreeRootsOneBracket2225
