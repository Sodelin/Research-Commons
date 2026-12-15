import ExecutableStepMesh1945
import Init.Data.Int.DivMod.Lemmas
set_option autoImplicit false
namespace NormalizedGrid
open ModulusZone (Value)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open StepMesh (Grid)

def gcd (x : Value) : Nat := Nat.gcd x.v.natAbs x.d.natAbs

private theorem dvdV (x : Value) : (Int.ofNat (gcd x)) ∣ x.v :=
  Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)

private theorem dvdD (x : Value) : (Int.ofNat (gcd x)) ∣ x.d :=
  Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)

private theorem positive_gcd (x : Value) : 0 < Int.ofNat (gcd x) := by
  have h : 0 < x.d.natAbs := Int.natAbs_pos.mpr (Int.ne_of_gt x.pos)
  exact Int.ofNat_lt.mpr (Nat.gcd_pos_of_pos_right _ h)

def norm (x : Value) : Value :=
  ⟨x.v/(Int.ofNat (gcd x)), x.d/(Int.ofNat (gcd x)),
   Int.ediv_pos_of_pos_of_dvd x.pos (weak (positive_gcd x)) (dvdD x)⟩

theorem same (x : Value) : Same x (norm x) := by
  let g := Int.ofNat (gcd x)
  have A : g*(norm x).v = x.v := Int.mul_ediv_cancel' (dvdV x)
  have B : g*(norm x).d = x.d := Int.mul_ediv_cancel' (dvdD x)
  change x.v * (norm x).d = (norm x).v * x.d
  rw [←A,←B,slide,switch (norm x).v g]

theorem coprime (x : Value) : Nat.gcd (norm x).v.natAbs (norm x).d.natAbs = 1 := by
  let g := gcd x
  have h : 0<g := Int.ofNat_lt.mp (positive_gcd x)
  have Q {v : Int} (d : (Int.ofNat g) ∣ v) : (v/(Int.ofNat g)).natAbs = v.natAbs/g := by
    have A := congrArg Int.natAbs (Int.mul_ediv_cancel' d)
    rw [Int.natAbs_mul] at A
    change g*(v/(Int.ofNat g)).natAbs = v.natAbs at A
    have F := congrArg (fun z : Nat => z/g) A
    change (g*(v/(Int.ofNat g)).natAbs)/g = v.natAbs/g at F
    rwa [Nat.mul_div_cancel_left _ h] at F
  change Nat.gcd (x.v/(Int.ofNat g)).natAbs (x.d/(Int.ofNat g)).natAbs = 1
  rw [Q (dvdV x),Q (dvdD x)]
  exact Nat.gcd_div_gcd_div_gcd_of_pos_right (Int.natAbs_pos.mpr (Int.ne_of_gt x.pos))

/-- Exact grid replay under any consistent aliases, preserving endpoints
    by caller choice and canonically reducing every internal seam. -/
def replay {k : Int} : {a b A B : Value} → Grid k a b → Same a A → Same b B → Grid k A B
  | _,_,_,_,.leaf H width,E,F =>
    .leaf (GaugeReplay.carryLe E F H) (fun s=>width (GaugeReplay.carrySep E.symm F.symm s))
  | _,_,_,_,@Grid.join _ _ m _ L R,E,F =>
    .join (replay L E (same m)) (replay R (same m) F)

def stored (k : Int) (a b : Value) (ab : le a b) : Grid k a b :=
  replay (ExecutableStepMesh.build k a b ab) rfl rfl

private def a := MovingWindow.atom 1
private def b := MovingWindow.atom 2
private def fixture := stored 8 a b (by decide)

#eval FixedScaleGuardScan.sample fixture |>.map (fun x => (x.v,x.d))
theorem fixture_count : ExecutableStepMesh.count fixture = 16 := rfl
#print axioms same
#print axioms coprime
#print axioms replay
end NormalizedGrid
