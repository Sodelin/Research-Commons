import PoleReflection
set_option autoImplicit false
namespace SimplePole
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV)
open PlaneTaylor (pt chain check check_iff)
open SegmentFTC (along)
open SegmentMesh (plus coord)
open AdjacentSplice (Same same_trans)
open PolygonMesh (Path Smooth Chords)
open MixedMesh (stage)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open StepMesh (Grid)
open MovingWindow (atom)
open EndpointMotion (add)
open WindowSlope (le)
open CutAudit (lt)
variable {c m n k : Int} {u w : Vector} {j : Nat}

def Side (c m n : Int) (h : lt (lo c) (hi c)) :=
  Path.edge h F (offset c m n) (pt m n)
def Good (c m n : Int) := check (offset c m n) (pt m n) (lo c) (hi c)=true

theorem side (ab : lt (lo c) (hi c)) (d : Good c m n)
    (g : Grid (stage j) (atom 0) (atom 1)) :
    ∃ v, Chords (-1) j (Side c m n ab) v ∧
      EqV v (plus (mirror (quadrature g)) (quadrature g)) := by
  have guard : Guard c m n := fun x l r =>
    (check_iff _ _ (weak ab)).mp d x ⟨l,r⟩
  obtain ⟨l,r⟩ := reflectGrid guard (positive j) g (refl _) (refl _)
  obtain ⟨_,_,q,e⟩ := combine l r
  exact ⟨_,⟨j,Nat.le_refl _,_,q⟩,e⟩

def square :=
  Path.join
    (Path.join
      (Side 0 1 0 (by unfold lt;decide))
      (Side 2 0 1 (by unfold lt;decide))
      (by unfold EqV Same;decide))
    (Path.join
      (Side 4 (-1) 0 (by unfold lt;decide))
      (Side 6 0 (-1) (by unfold lt;decide))
      (by unfold EqV Same;decide))
    (by unfold EqV Same;decide)

theorem ready : Smooth square :=
  ⟨⟨smooth _ (by decide),smooth _ (by decide)⟩,⟨smooth _ (by decide),smooth _ (by decide)⟩⟩

def double (u : Vector) := plus u u
def four (u : Vector) := double (double (plus (mirror u) u))

theorem grid (g : Grid (stage j) (atom 0) (atom 1)) (i : Bool) :
    ∃ x, Late (PolygonChord.sums (-1) i square) j x ∧ Same x (coord i (four (quadrature g))) := by
  obtain ⟨a,ha,ea⟩ := side (c:=0) (m:=1) (n:=0) (by unfold lt;decide) (by unfold Good;decide) g
  obtain ⟨b,hb,eb⟩ := side (c:=2) (m:=0) (n:=1) (by unfold lt;decide) (by unfold Good;decide) g
  obtain ⟨c,hc,ec⟩ := side (c:=4) (m:=-1) (n:=0) (by unfold lt;decide) (by unfold Good;decide) g
  obtain ⟨d,hd,ed⟩ := side (c:=6) (m:=0) (n:=-1) (by unfold lt;decide) (by unfold Good;decide) g
  have q : Chords (-1) j square (plus (plus a b) (plus c d)) :=
    ⟨_,_,⟨a,b,ha,hb,rfl⟩,⟨c,d,hc,hd,rfl⟩,rfl⟩
  refine ⟨_,ChordReflection.includeLate ((PolygonMesh.chords square (-1) i j _).mpr ⟨_,q,rfl⟩),?_⟩
  have e := PlaneTaylor.join (PlaneTaylor.join ea eb) (PlaneTaylor.join ec ed)
  cases i
  · exact e.2
  exact e.1

private theorem flipZero (x : Value) : (add (OrientedCut.neg x) x).v=0 := by
  change (-x.v)*x.d+x.v*x.d=0
  rw [timesComm (-x.v),timesNeg,timesComm x.d,comm,PairArithmetic.inverse]

private theorem dz {x : Value} (e : x.v=0) : (add x x).v=0 := by
  change x.v*x.d+x.v*x.d=0
  rw [e,zeroTimes,Int.add_zero]

theorem real_zero : RationalAnchor.At (PolygonChord.sums (-1) true square) (atom 0) := by
  refine RationalAnchor.strict ?_ (PolygonChord.polygon square ready (-1) true).1.2
  intro n
  obtain ⟨g⟩ := StepMesh.supply (show le (atom 0) (atom 1) from weak (positive 0)) (stage n)
  obtain ⟨x,l,e⟩ := grid g true
  refine ⟨x,l,same_trans e ?_⟩
  have q : (coord true (four (quadrature g))).v=0 := dz (dz (flipZero (quadrature g).1))
  unfold Same
  rw [q,zeroTimes]
  exact (zeroTimes _).symm

#print axioms side
#print axioms ready
#print axioms grid
#print axioms real_zero
end SimplePole
