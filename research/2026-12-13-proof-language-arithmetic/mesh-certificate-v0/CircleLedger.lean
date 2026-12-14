import CircleRefine
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open MovingWindow (atom)
open RelationalTail (Sep Lower Upper Family Supply Late Cauchy)
open MixedMesh (stage)
open StepMesh (Grid)
open WindowSlope (le)
open EndpointMotion (add)
open SimplePole (imag mag loSum hiSum narrow8 bounds)
open CutAudit (lt)
variable {k : Int} {x y z l u v w : Value} {i j : Nat}

private theorem zero (a : Int) : 0+a=a := by rw [comm,Int.add_zero]
theorem plus_zero (x : Value) : add x (atom 0)=x := by
  unfold add AdjacentSplice.plus atom
  congr 1
  · rw [zeroTimes,Int.add_zero,timesComm,Int.one_mul]
  rw [timesComm,Int.one_mul]

private theorem empty (k : Int) : ∃ g : Grid k (atom 0) (atom 0), hiSum g=atom 0 := by
  have e : ¬Sep k (atom 0) (atom 0) := by
    change ¬1*1 ≤ k*(0*1-0*1)
    rw [diag,Int.mul_zero,Int.one_mul]
    exact noLt (refl 0)
  exact ⟨.leaf (refl _) e,by rfl⟩

inductive Done (k : Int) : Nat → Value → Prop where
  | zero : Done k 0 (atom 0)
  | more {i l} : Done k i l → (g : Grid k (atom 0) (atom 1)) → Done k (i+1) (add l (hiSum g))

def Ledger (k : Int) (i : Nat) (x r : Value) :=
  ∃ l, Done k i l ∧ ∃ g : Grid k (atom 0) x, le r (add l (hiSum g))

theorem start (k : Int) : Ledger k 0 (atom 0) (atom 0) := by
  obtain ⟨g,h⟩ := empty k
  exact ⟨_,.zero,g,by rw [h,plus_zero];exact refl _⟩

theorem seam_top (i : Nat) :
    Top (vertex i (atom 1)) (vertex (i+1) (atom 0)) (atom 0) := by
  apply top_test.mpr
  refine ⟨refl _,?_⟩
  dsimp only [sqGap,vertex]
  rw [←(seam i).1,←(seam i).2,diag,diag]
  unfold sq
  rw [zeroTimes,Int.add_zero,Int.mul_zero,zeroTimes]
  exact refl _

-- A single straight chord may cross any number of chart boundaries.
inductive Route : Nat → Value → Nat → Value → Prop where
  | part {i x y} : le (atom 0) x → le x y → le y (atom 1) → Route i x i y
  | axis (i : Nat) : Route i (atom 1) (i+1) (atom 0)
  | join {i j m x y z} : Route i x j y → Route j y m z → Route i x m z

theorem insert (e : Route i x j y) (d : Ledger k i x l) :
    ∃ u, Top (vertex i x) (vertex j y) u ∧ Ledger k j y (add l u) := by
  induction e generalizing l with
  | part ax xy _ =>
    obtain ⟨g⟩ := StepMesh.supply xy k
    obtain ⟨p,f,h,q⟩ := d
    exact ⟨_,bound (lengths ax g) _,p,f,h.join g,by
      change le _ (add p (add (hiSum h) (hiSum g)))
      rw [←assoc]
      exact both q (refl _)⟩
  | axis i =>
    obtain ⟨g,h⟩ := empty k
    obtain ⟨p,f,r,q⟩ := d
    exact ⟨_,seam_top i,_,.more f r,g,by rw [h,plus_zero,plus_zero];exact q⟩
  | join _ _ a b =>
    obtain ⟨u,r,f⟩ := a d
    obtain ⟨v,t,g⟩ := b f
    rw [assoc] at g
    exact ⟨_,triangle r t,g⟩

inductive Polygon : Nat → Value → Nat → Value → Value → Prop where
  | edge {i j x y l} : Route i x j y → Bottom (vertex i x) (vertex j y) l → Polygon i x j y l
  | join {i j m x y z l r} : Polygon i x j y l → Polygon j y m z r → Polygon i x m z (add l r)

theorem run (e : Polygon i x j y u) (d : Ledger k i x l) : Ledger k j y (add l u) := by
  induction e generalizing l with
  | edge f h =>
    obtain ⟨a,t,p,q,g,r⟩ := insert f d
    exact ⟨p,q,g,trans (monotone l (dominate h t)) r⟩
  | join _ _ a b =>
    rw [←assoc]
    exact b (a d)

#print axioms seam_top
#print axioms start
#print axioms insert
#print axioms run
end CircleChart
