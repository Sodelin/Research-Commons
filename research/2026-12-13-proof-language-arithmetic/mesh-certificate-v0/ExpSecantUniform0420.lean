import ExpSecantBand0420
set_option autoImplicit false
namespace CoefficientPole.ExpSecantUniform0420
open ModulusZone (Value)
open CutHost (Point less)
open CutAudit (lt)
open WindowSlope (le)
open MetricChart (Close)
open RelationalTail (Sep Lower Upper Late lower_cutoff)
open RealGrid (guess)
open NamedGraph (constant Agree)
open CompletedExpCut0400 (exp)
open ExpUniform0420 (HeightWindow)
open ActualExpDerivative0415 (secant)

private theorem double {k : Int} (K : 0<k) : 0<2*k := Int.mul_pos (by decide) K

private theorem exactGaps (c : Value) {r : Int} (R : 0<r) :
    Sep r (GaugeBalls.low c r R) c ∧ Sep r c (GaugeBalls.high c r R) := by
  constructor
  · change (r*c.d)*c.d≤r*(c.v*(r*c.d)-(r*c.v-c.d)*c.d)
    have H : c.v*(r*c.d)-(r*c.v-c.d)*c.d=c.d*c.d := by
      rw [Int.sub_mul]
      have E : c.v*(r*c.d)=(r*c.v)*c.d := by ac_rfl
      omega
    rw [H,Int.mul_assoc]
    exact Int.le_refl _
  · change c.d*(r*c.d)≤r*((r*c.v+c.d)*c.d-c.v*(r*c.d))
    have H : (r*c.v+c.d)*c.d-c.v*(r*c.d)=c.d*c.d := by
      rw [Int.add_mul]
      have E : c.v*(r*c.d)=(r*c.v)*c.d := by ac_rfl
      omega
    rw [H,show c.d*(r*c.d)=r*(c.d*c.d) by ac_rfl]
    exact Int.le_refl _

private theorem width (c : Value) {k r : Int} (R : 0<r) (KR : 2*k<r) :
    ¬Sep k (GaugeBalls.low c r R) (GaugeBalls.high c r R) := by
  change ¬(r*c.d)*(r*c.d)≤k*((r*c.v+c.d)*(r*c.d)-(r*c.v-c.d)*(r*c.d))
  intro H
  have E : (r*c.v+c.d)*(r*c.d)-(r*c.v-c.d)*(r*c.d)=2*(c.d*(r*c.d)) := by
    rw [Int.add_mul,Int.sub_mul,show (2:Int) = 1+1 by decide,Int.add_mul,Int.one_mul]
    omega
  rw [E,←Int.mul_assoc k 2 _,Int.mul_comm k 2] at H
  exact Int.not_le_of_gt (Int.mul_lt_mul_of_pos_right KR (Int.mul_pos c.pos (Int.mul_pos R c.pos)))
    (by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using H)

private theorem tests {T : Point} {c : Value} {r : Int} (R : 0<r)
    (C : Close (2*r) (guess T) (constant c)) :
    T.L (GaugeBalls.low c r R) ∧ T.U (GaugeBalls.high c r R) := by
  obtain ⟨n,N⟩ := C
  have G := exactGaps c R
  refine ⟨(RealGrid.tests T _).1.mp ⟨_,double R,n,?_⟩,(RealGrid.tests T _).2.mp ⟨_,double R,n,?_⟩⟩
  · intro x X
    exact (RelationalTail.split G.1 x).resolve_right ((N x c X ⟨n,Nat.le_refl _,rfl⟩).1)
  · intro x X
    exact (RelationalTail.split G.2 x).resolve_left ((N x c X ⟨n,Nat.le_refl _,rfl⟩).2)

private theorem commonWidth {F G : RelationalTail.Family} {p q : Value} {k : Int} (K : 0<k)
    (N : ¬Sep k p q) (FL : Lower F p) (FU : Upper F q) (GL : Lower G p) (GU : Upper G q) :
    Close k F G := by
  have eventual {H : RelationalTail.Family} (L : Lower H p) (U : Upper H q) :
      ∃ n, ∀ z, Late H n z → le p z ∧ le z q := by
    obtain ⟨k,K,i,I⟩ := L
    obtain ⟨j,J,t,T⟩ := U
    exact ⟨max i t,fun z Z =>
      ⟨Int.le_of_lt (RelationalTail.pos K (I z (lower_cutoff (Nat.le_max_left ..) Z))),
       Int.le_of_lt (RelationalTail.pos J (T z (lower_cutoff (Nat.le_max_right ..) Z)))⟩⟩
  obtain ⟨n,F0⟩ := eventual FL FU
  obtain ⟨m,G0⟩ := eventual GL GU
  refine ⟨max n m,fun x y X Y => ?_⟩
  have PX := F0 x (lower_cutoff (Nat.le_max_left ..) X)
  have PY := G0 y (lower_cutoff (Nat.le_max_right ..) Y)
  exact ⟨fun E => N (CutMesh.left K PX.1 (CutMesh.right K PY.2 E)),
    fun E => N (CutMesh.left K PY.1 (CutMesh.right K PX.2 E))⟩

/-- The derivative's full two-moving-point estimate admits one shared
    height-space modulus on an arbitrary bounded completed interval. -/
theorem uniform (l u : Value) {k : Int} (K : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ T U V : Point,
      HeightWindow l u T → HeightWindow l u U → HeightWindow l u V →
      (less U V ∨ less V U) →
      Close m (guess T) (guess U) → Close m (guess T) (guess V) →
      Close k (guess (exp T)) (secant U V) := by
  obtain ⟨a,b,A,AB,O,H⟩ := ExpUniform0420.practicalChart l u
  obtain ⟨_,BP,F⟩ := ExpUniform0420.uniform l u
  let r := max (2*k) a.d+1
  have R : 0<r := by
    dsimp [r]
    have L := Int.le_max_left (2*k) a.d
    have KK := double K
    omega
  have RA : a.d<r := by
    dsimp [r]
    have L := Int.le_max_right (2*k) a.d
    omega
  have RK : 2*k<r := by
    dsimp [r]
    have L := Int.le_max_left (2*k) a.d
    omega
  refine ⟨_,double (double (double (Int.mul_pos (double (double (double (double R)))) BP))),?_⟩
  intro T U V HT HU HV E CT DT
  have TU := F (2*(2*r)) (double (double R)) T U HT HU CT
  have TV := F (2*(2*r)) (double (double R)) T V HT HV DT
  have M := RealGrid.ready (exp T)
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree (show Agree (guess (exp T)) (guess (exp T)) from ⟨M.2,M.2⟩) (double (double R))
  obtain ⟨i,I⟩ := RealGrid.left (H T HT).1
  obtain ⟨c,C⟩ := M.1 (max n i)
  have AC := Int.le_of_lt (I c (lower_cutoff (Nat.le_max_right ..) C))
  let p := GaugeBalls.low c r R
  let q := GaugeBalls.high c r R
  have PP : 0<p.v := by
    have E := ReciprocalOrder0330.guardPositive A AC
    have F := Int.mul_lt_mul_of_pos_right RA (ReciprocalOrder0330.pointPositive A AC)
    exact Int.sub_pos_of_lt (Int.lt_of_le_of_lt E F)
  have D : Close (2*(2*r)) (guess (exp T)) (constant c) := by
    refine ⟨n,?_⟩
    rintro x z X ⟨_,_,E0⟩
    change z=c at E0
    rw [E0]
    exact N x c X (lower_cutoff (Nat.le_max_left ..) C)
  have DX := tests R (NamedContinuity.clip (double R) (show 2*r≤2*(2*r) by have E := double R; omega) D)
  have DY := tests R (NamedContinuity.join M.1 (NamedContinuity.reverse TU) D)
  have DZ := tests R (NamedContinuity.join M.1 (NamedContinuity.reverse TV) D)
  have result {U V : Point} (HU : HeightWindow l u U) (HV : HeightWindow l u V)
      (UV : less U V) (PL : (exp U).L p) (QU : (exp V).U q) :
      Close k (guess (exp T)) (secant U V) := by
    obtain ⟨L,U0⟩ := ExpSecantBand0420.ascending A AB O (H U HU).2.2 (H V HV).2.2 UV PP PL QU
    exact commonWidth K (width c R RK) (RealGrid.lower DX.1) (RealGrid.upper DX.2) L U0
  rcases E with E|E
  · exact result HU HV E DY.1 DZ.2
  · exact SignedQuotient.change_side.mpr (result HV HU E DZ.1 DY.2)

#print axioms uniform
end CoefficientPole.ExpSecantUniform0420
