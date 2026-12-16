import CompletedMeshSupply0425
import RealExpConvergence0425
set_option autoImplicit false

namespace CompletedMeshIntegral0425
open ModulusZone (Value)
open CutHost (Point less)
open RealTagTree0420 (Graph Tree)
open RealGrid (Fine)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree constant)
open MetricChart (Close)
open MixedMesh (stage)
open CoefficientPole.ExpUniform0420 (HeightWindow)
open CoefficientPole.CompletedExpCut0400 (exp)
open CoefficientPole.RealMeshReverse0420 (increment)

/-- A reading is a real tree score, sampled late enough to certify its
    own arithmetic precision. The mesh and readout cutoffs are separate. -/
def readings (G : Graph) (X Y : Point) : Family := fun n w =>
  ∃ S, Tree G (stage n) X Y S ∧ Late S n w ∧ Close (stage n) (constant w) S

theorem weaken {G : Graph} {X Y : Point} {S : Family} {i j : Int}
    (I : 0<i) (IJ : i≤j) (T : Tree G j X Y S) : Tree G i X Y S := by
  induction T with
  | leaf XY F T0 V =>
    obtain ⟨p,q,P,Q,N⟩ := F
    refine .leaf XY ⟨p,q,P,Q,fun H => N ?_⟩ T0 V
    exact Int.le_trans H (Int.mul_le_mul_of_nonneg_right IJ
      (Int.le_of_lt (Int.sub_pos_of_lt (RelationalTail.pos I H))))
  | join _ _ L R => exact .join L R

private theorem pos (n : Nat) : 0<stage n := SignedOrderCore.positive n

private theorem cofinal {j : Int} (J : 0<j) :
    ∃ n : Nat, ∀ i, n≤i → j≤stage i := by
  obtain ⟨n,N⟩ := SignedOrderCore.oneRep J
  refine ⟨n,fun i I => ?_⟩
  rw [N]
  change Int.ofNat (n+1)≤Int.ofNat i+1
  change (↑(n+1):Int) ≤ (↑i:Int)+1
  rw [Int.ofNat_add]
  exact Int.add_le_add_right (Int.ofNat_le.mpr I) _

theorem supply {G : Graph} {X Y : Point} (XY : less X Y)
    (G0 : ∀ t : Value, less X (CutHost.rat t) → less (CutHost.rat t) Y →
      ∃ V, G (CutHost.rat t) V) : Supply (readings G X Y) := by
  intro n
  obtain ⟨S,T⟩ := CompletedMeshSupply0425.openSupply (pos n) XY G0
  have R := RealTagTree0420.complete T
  obtain ⟨d,D⟩ := NamedContinuity.close_of_agree (show Agree S S from ⟨R.2,R.2⟩) (pos n)
  obtain ⟨w,W⟩ := R.1 (max d n)
  refine ⟨w,n,Nat.le_refl _,S,T,lower_cutoff (Nat.le_max_right ..) W,⟨d,?_⟩⟩
  rintro x y ⟨_,_,E⟩ Y
  change x=w at E
  rw [E]
  exact D w y (lower_cutoff (Nat.le_max_left ..) W) Y

/-- A uniform mesh accuracy at the level of whole completed score names
    induces accuracy of the independently sampled aggregate. No
    uniform cutoff for the private arithmetic of all trees is presumed. -/
theorem compare {G : Graph} {X Y : Point} {F : Family}
    (SF : Supply F) (CF : Cauchy F)
    (U : ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ S, Tree G m X Y S → Close k S F)
    {j : Int} (J : 0<j) : Close j (readings G X Y) F := by
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
  obtain ⟨m,M,C⟩ := U _ J4
  obtain ⟨a,A⟩ := cofinal M
  obtain ⟨b,B⟩ := cofinal J4
  obtain ⟨c,D⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨CF,CF⟩) J2
  let n := max a (max b c)
  have NA : a≤n := Nat.le_max_left ..
  have NB : b≤n := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have NC : c≤n := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  refine ⟨n,?_⟩
  rintro x y ⟨i,I,S,T,X,XN⟩ Y
  obtain ⟨d,E⟩ := NamedContinuity.clip J4 (B i (Nat.le_trans NB I)) XN
  obtain ⟨r,R⟩ := C S (weaken M (A i (Nat.le_trans NA I)) T)
  let t := max d (max r c)
  obtain ⟨z,Z⟩ := (RealTagTree0420.complete T).1 t
  obtain ⟨v,V⟩ := SF t
  have TD : d≤t := Nat.le_max_left ..
  have TR : r≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have TC : c≤t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have XZ := E x z ⟨d,Nat.le_refl _,rfl⟩ (lower_cutoff TD Z)
  have ZV := R z v (lower_cutoff TR Z) (lower_cutoff TR V)
  have VY := D v y (lower_cutoff TC V) (lower_cutoff NC Y)
  exact TubeAtlas.near_join (TubeAtlas.near_join XZ ZV) VY

theorem agrees {G : Graph} {X Y : Point} {F : Family}
    (SF : Supply F) (CF : Cauchy F)
    (U : ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ S, Tree G m X Y S → Close k S F) :
    Agree (readings G X Y) F ∧ Cauchy (readings G X Y) := by
  have agree : Agree (readings G X Y) F := by
    constructor
    · intro j J
      obtain ⟨n,N⟩ := compare SF CF U J
      exact ⟨n,fun x y X Y => (N x y X Y).2⟩
    · intro j J
      obtain ⟨n,N⟩ := compare SF CF U J
      exact ⟨n,fun y x Y X => (N x y X Y).1⟩
  exact ⟨agree,NamedGraph.trans SF agree ⟨agree.2,agree.1⟩ |>.1⟩

def expGraph : Graph := fun T V => V=exp T
def expIntegralName (X Y : Point) : Family := readings expGraph X Y

theorem exponential {l u : Value} {X Y : Point} (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    (XY : less X Y) :
    RateGate.Ready (expIntegralName X Y) ∧ Agree (expIntegralName X Y) (increment exp X Y) := by
  have RX := RealGrid.ready (exp X)
  have RY := RealGrid.ready (exp Y)
  have E := agrees (PrimitiveIncrement.supply RY.1 RX.1) (PrimitiveIncrement.below RY.2 RX.2)
    (G:=expGraph) (X:=X) (Y:=Y) (fun k K => by
      obtain ⟨m,M,H⟩ := CoefficientPole.RealExpConvergence0425.uniform l u K
      exact ⟨m,M,fun S T => H X Y S HX HY T⟩)
  exact ⟨⟨supply XY (fun t _ _ => ⟨exp (CutHost.rat t),rfl⟩),E.2⟩,E.1⟩

def expIntegral {l u : Value} {X Y : Point} (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    (XY : less X Y) : Point :=
  let R := (exponential HX HY XY).1
  CutHost.value (CutShape.cut R.1 R.2)

theorem expIntegralReads {l u : Value} {X Y : Point} (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    (XY : less X Y) : Agree (CutHost.name (expIntegral HX HY XY)) (increment exp X Y) := by
  obtain ⟨R,C⟩ := exponential HX HY XY
  have N := CutHost.name_exact (expIntegral HX HY XY)
  have E := (RelationalTail.same_iff N.1 R.1 N.2.1 R.2).mpr (fun p => (N.2.2 p).1)
  exact NamedGraph.trans R.1 E C

#print axioms supply
#print axioms compare
#print axioms exponential
#print axioms expIntegralReads
end CompletedMeshIntegral0425
