import JetCompleted
import RationalProgramFTC
set_option autoImplicit false
namespace JetFTC
open ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval verify sound Tree)
open PoleFixture (In)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
open MovingWindow (Near)
variable {a b x y z u v t : Value} {f : Form} {tree : Tree} {k j : Int}

open SignedOrderCore (positive refl weak)
open CutHost (Point)

theorem recode (h : Safe a b f) (hx : In a b x) (e : Same x y)
    (p : derivative f x u) (q : derivative f y v) : Same u v := by
  obtain ⟨A,pa,al,ar⟩ := scales_formal f x.d x.v y.pos
  obtain ⟨B,pb,bl,br⟩ := scales_formal f y.d y.v x.pos
  rw [Int.mul_comm y.d x.d,←e] at bl br
  let F := formal f (x.d*y.d) (x.v*y.d)
  have g : F.1*u.d=u.v*F.2 := by
    dsimp only [F]
    rw [al,ar,Int.mul_assoc,show (formal f x.d x.v).1*u.d=u.v*(formal f x.d x.v).2 from p];ac_rfl
  have m : F.1*v.d=v.v*F.2 := by
    dsimp only [F]
    rw [bl,br,Int.mul_assoc,show (formal f y.d y.v).1*v.d=v.v*(formal f y.d y.v).2 from q];ac_rfl
  have r : 0<F.2 := by dsimp only [F]; rw [ar]; exact Int.mul_pos pa (formal_nonzero h hx)
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt r)
  calc
    _ = u.v*F.2*v.d := by ac_rfl
    _ = v.v*F.2*u.d := by rw [←g,←m];ac_rfl
    _ = _ := by ac_rfl

private theorem near (hk : 0<k) (p : sharp k (u.v,u.d) (v.v,v.d)) : Near k u v := by
  change k*absI (u.v*v.d-v.v*u.d) < absI (u.d*v.d) at p
  rw [show absI (u.d*v.d)=u.d*v.d from Int.natAbs_of_nonneg (Int.le_of_lt (Int.mul_pos u.pos v.pos))] at p
  have s {z : Int} (l : z≤absI (u.v*v.d-v.v*u.d)) : k*z < u.d*v.d :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hk)) p
  constructor
  · apply Int.not_le_of_gt
    exact s (by unfold absI; omega)
  apply Int.not_le_of_gt
  rw [Int.mul_comm v.d u.d]
  exact s Int.le_natAbs

theorem pair (cert : verify a b tree f=true) (hk : 0<k) (hx : In a b x)
    (hy : In a b y) (p : derivative f x u) (q : derivative f y v)
    (m : Near (2*k*gain a b f) x y) : Near k u v := by
  by_cases e : x.v*y.d=y.v*x.d
  · have g : u.v*v.d=v.v*u.d := recode (sound cert) hx e p q
    exact ⟨fun bad => Int.ne_of_lt (RelationalTail.pos hk bad) g,
           fun bad => Int.ne_of_lt (RelationalTail.pos hk bad) g.symm⟩
  have h : 0<2*k := Int.mul_pos (positive 1) hk
  obtain ⟨d,_,l⟩ := analytic cert hx hy h e m
  have r := flip (analytic cert hy hx h (fun w => e w.symm) ⟨m.2,m.1⟩).2.2
  let F := slope f x y
  have b' : 0<F.2*F.2 := by
    rcases Int.lt_or_gt_of_ne d with t|t
    · exact Int.mul_pos_of_neg_of_neg t t
    exact Int.mul_pos t t
  let z : Value := ⟨F.1*F.2,F.2*F.2,b'⟩
  have E : rawSame F (z.v,z.d) := by dsimp only [rawSame,z];ac_rfl
  have L := near (u:=z) (v:=u) h (pass l E p (Int.ne_of_gt b') (Int.ne_of_gt u.pos))
  have R := near (u:=z) (v:=v) h (pass r E q (Int.ne_of_gt b') (Int.ne_of_gt v.pos))
  exact ⟨fun bad => (RelationalTail.split bad z).elim L.2 R.1,
    fun bad => (RelationalTail.split bad z).elim R.2 L.1⟩

theorem uniform (cert : verify a b tree f=true) : RationalDensity.Uniform (derivative f) a b :=
  fun _ hk => ⟨_,Int.mul_pos (Int.mul_pos (positive 1) hk) (gain_pos (sound cert)),
    fun _ _ _ _ ax xb ay yb p q m => pair cert hk ⟨ax,xb⟩ ⟨ay,yb⟩ p q m⟩

theorem real (cert : verify a b tree f=true) (ab : lt a b) :
    RationalProgram.Result (derivative f) a b := by
  obtain ⟨s,h,_⟩ := reverse cert ab (refl _) ab (refl _)
  exact ⟨s,h,fun _ _ => RealWindow.restriction s h,fun T e =>
    WindowFTC.derivative s h e (RationalDensity.thin (weak ab) (dense (sound cert) (refl _) (refl _))
      (uniform cert) T.L T.U ⟨T.core,e⟩)⟩

#print axioms recode
#print axioms pair
#print axioms uniform
#print axioms real
end JetFTC
