import CompletedAffineMeshScale0300
set_option autoImplicit false
namespace CoefficientPole.CompletedAffineMeshScaleRecode0300
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (constant Agree)
open AdjacentSplice (Same same_trans)
open CompletedAffineMeshScale0300 (scale scaleLate complete)
open RationalProgram (inv)
local notation "M" => RealLinear.mul

/-- Every sufficiently late source reading matches the target exactly,
    with a source cutoff that depends only on the requested target cutoff. -/
theorem fromDelayedUnscaled {F G : Family} (SG : Supply G) (CG : Cauchy G)
    (H : ∀ n, ∃ d, ∀ x, Late F d x → ∃ y, Late G n y ∧ Same x y) :
    Cauchy F ∧ Agree F G := by
  have near (j : Int) (J : 0<j) : MetricChart.Close j F G := by
    have J2 := SignedOrderCore.mulPos (SignedOrderCore.positive 1) J
    obtain ⟨n,N⟩ := NamedContinuity.close_of_agree (show Agree G G from ⟨CG,CG⟩) J2
    obtain ⟨d,D⟩ := H n
    refine ⟨max n d,fun u v U V => ?_⟩
    obtain ⟨y,Y,E⟩ := D u (lower_cutoff (Nat.le_max_right n d) U)
    exact TubeAtlas.near_join (CanonicalSecant.same_near J2 E)
      (N y v Y (lower_cutoff (Nat.le_max_left n d) V))
  have B : Agree F G := by
    constructor <;> intro j J <;> obtain ⟨n,N⟩ := near j J
    · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
    · exact ⟨n,fun x y X Y => (N y x Y X).1⟩
  exact ⟨(NamedGraph.trans SG B ⟨B.2,B.1⟩).1,B⟩

theorem fromDelayed (s : Value) {F G : Family} (SF : Supply F) (CF : Cauchy F) (CG : Cauchy G)
    (H : ∀ n, ∃ d, ∀ x, Late F d x → ∃ y, Late G n y ∧ Same (M s x) y) :
    Agree (scale s F) G := by
  apply CompletedAffineMeshScale0300.fromCofinal s SF CF CG
  intro n
  obtain ⟨d,D⟩ := H n
  obtain ⟨x,X⟩ := SF (max n d)
  obtain ⟨y,Y,E⟩ := D x (lower_cutoff (Nat.le_max_right n d) X)
  exact ⟨x,y,lower_cutoff (Nat.le_max_left n d) X,Y,E⟩

/-- The fixed affine multiplier respects independent completed names. -/
theorem congr (s : Value) {F G : Family}
    (SF : Supply F) (SG : Supply G) (CF : Cauchy F) (CG : Cauchy G) (A : Agree F G) :
    Agree (scale s F) (scale s G) := by
  have U := BernsteinLocalMargin2140.rationalCenter (a:=s) (b:=s) (x:=s)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have comm (x y : Value) : M x y = M y x := by
    have ext {u v : Value} (A : u.v=v.v) (B : u.d=v.d) : u=v := by
      cases u; cases v; cases A; cases B; rfl
    exact ext (Int.mul_comm _ _) (Int.mul_comm _ _)
  have R (F : Family) : RealLinear.Reads F (constant s) (scale s F) := by
    constructor
    · intro n v V
      obtain ⟨x,X,rfl⟩ := scaleLate.mp V
      exact ⟨x,s,X,⟨n,Nat.le_refl _,rfl⟩,by rw [comm]; rfl⟩
    · intro n x y X Y
      obtain ⟨_,_,E⟩ := Y
      change y=s at E
      subst y
      exact scaleLate.mpr ⟨x,X,comm _ _⟩
  exact ⟨RealLinear.compare (R F) (R G) SG CG U.1 U.2.1 A,
    RealLinear.compare (R G) (R F) SF CF U.1 U.2.1 ⟨A.2,A.1⟩⟩

/-- A nonzero scalar's inverse gives agreement with the original name,
    including negative factors and noncanonical rational encodings. -/
theorem inverse (s : Value) (Q : s.v≠0) {F : Family} (SF : Supply F) (CF : Cauchy F) :
    Agree (scale (inv s) (scale s F)) F := by
  have S := complete s SF CF
  apply CompletedAffineMeshScale0300.fromCofinal _ S.1 S.2 CF
  intro n
  obtain ⟨x,X⟩ := SF n
  refine ⟨M s x,x,scaleLate.mpr ⟨x,X,rfl⟩,X,?_⟩
  have E := CancelledHoleAudit2325.cancel_mul_inv s x Q
  simpa only [Same,RealLinear.mul,Int.mul_comm] using E

theorem reflect (s : Value) (Q : s.v≠0) {F G : Family}
    (SF : Supply F) (SG : Supply G) (CF : Cauchy F) (CG : Cauchy G)
    (E : Agree (scale s F) (scale s G)) : Agree F G := by
  obtain ⟨SF',CF'⟩ := complete s SF CF
  obtain ⟨SG',CG'⟩ := complete s SG CG
  have A := inverse s Q SF CF
  have B := inverse s Q SG CG
  have C := congr (inv s) SF' SG' CF' CG' E
  exact NamedGraph.trans (complete (inv s) SF' CF').1 ⟨A.2,A.1⟩
    (NamedGraph.trans (complete (inv s) SG' CG').1 C B)

#print axioms fromDelayedUnscaled
#print axioms fromDelayed
#print axioms congr
#print axioms inverse
#print axioms reflect
end CoefficientPole.CompletedAffineMeshScaleRecode0300
