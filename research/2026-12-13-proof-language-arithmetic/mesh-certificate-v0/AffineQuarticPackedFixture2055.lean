import AffineQuarticRegression2050
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace CoefficientPole.AffineQuarticPackedFixture
open AffineQuarticRegression (rebase)
open BernsteinGeneric2035 (eval)

def ctrlList : List Int := [72478103520,-14495139744,-36238108416,7248497664,115964608512,289910784000]
def ctrl (i : Nat) : Int := ctrlList[i]?.getD 0

theorem exactControls (i : Nat) (I : i≤5) :
    BernsteinRawCompile.controls rebase.num i = ctrl i := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with H|H|H|H|H|H <;>
    subst i <;> rfl

theorem exactEvaluation (u v : Int) :
    eval (BernsteinRawCompile.controls rebase.num) u v 5 = eval ctrl u v 5 :=
  BernsteinGeneric2035.congr u v 5 exactControls

theorem exactStock : CompiledBernsteinFTC.normalizedStock rebase = 515396075520 := rfl
theorem fullReserve : CompiledBernsteinFTC.normalizedStock rebase=1048576*491520 := rfl
theorem halfReserve : CompiledBernsteinFTC.normalizedStock rebase=2097152*245760 := rfl

def cleft (cs : List Int) : List Int :=
  (List.range 6).map fun i=>BernsteinSplitGeneric2040.left 5 (fun j=>cs[j]?.getD 0) i
def cright (cs : List Int) : List Int :=
  (List.range 6).map fun i=>BernsteinSplitGeneric2040.right 5 (fun j=>cs[j]?.getD 0) i

def walk (lo hi : Int) (cs : List Int) : Nat → Bool × Nat
  | 0 => (cs.all (fun x => decide (lo≤x ∧ x≤hi)),1)
  | n+1 =>
    if cs.all (fun x => decide (lo≤x ∧ x≤hi)) then (true,1)
    else
      let l := walk (32*lo) (32*hi) (cleft cs) n
      if l.1 then
        let r := walk (32*lo) (32*hi) (cright cs) n
        (r.1,1+l.2+r.2)
      else (false,1+l.2)

def fixture (lo : Int) (n : Nat) : Bool × Nat := walk lo 289910784000 ctrlList n
#eval (fixture 491520 9, fixture 491520 10, fixture 245760 8, fixture 245760 9)
#print axioms exactControls
#print axioms exactEvaluation
#print axioms fullReserve
end CoefficientPole.AffineQuarticPackedFixture
