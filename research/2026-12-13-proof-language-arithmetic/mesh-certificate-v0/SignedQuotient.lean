import ZeroOrdinary
import MetricProbe
import PrimitiveRecode
set_option autoImplicit false
namespace SignedQuotient
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Sep Lower Upper lower_cutoff)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same delta)
open WindowSlope (area le)
open CutAudit (lt)
open AnchoredMean (Up)
open NamedGraph (constant Agree)
open PrimitiveRate (formed)
open EndpointMotion (add)
open OrientedCut (neg)
open MetricChart (Close)
open ReverseLocal (atPoint)
variable {X Y F G A B M : Family} {x y f g z : Value} {n : Nat} {k : Int}

/-- Signed change of primitive divided by signed displacement.
    Only exact coincidence of the two finite abscissae is excluded. -/
def rate (X F Y G : Family) : Family := fun n z =>
  ∃ x f y g, Late X n x ∧ Late F n f ∧ Late Y n y ∧ Late G n g ∧
    ¬Same x y ∧ Same (area x y z) (add g (neg f))

theorem swap (h : Same (area x y z) (add g (neg f))) :
    Same (area y x z) (add f (neg g)) := by
  dsimp only [Same,area,delta,add,AdjacentSplice.plus,OrientedCut.neg] at h ⊢
  rw [timesComm (-f.v),timesNeg,timesComm g.d f.v,←Int.sub_eq_add_neg] at h
  rw [timesComm (-g.v),timesNeg,timesComm f.d g.v,←Int.sub_eq_add_neg,
    timesComm x.d y.d,timesComm f.d g.d,←diff (x.v*y.d),←diff (f.v*g.d)]
  have nt (i j : Int) : (-i)*j = -(i*j) := by rw [timesComm,timesNeg,timesComm]
  rw [nt,nt,nt,h]

theorem reverse (h : rate X F Y G n z) : rate Y G X F n z := by
  obtain ⟨u,v,r,s,i,j,p,q,w,e⟩ := h
  exact ⟨r,s,u,v,p,q,i,j,fun bad => w (Eq.symm bad),swap e⟩

theorem late : Late (rate X F Y G) n z ↔ rate X F Y G n z := by
  constructor
  · rintro ⟨j,h,a,v,b,w,r,s,t,p,o,e⟩
    exact ⟨a,v,b,w,lower_cutoff h r,lower_cutoff h s,lower_cutoff h t,lower_cutoff h p,o,e⟩
  exact fun e => ⟨n,Nat.le_refl n,e⟩

theorem positive (h : Up X Y) (F G : Family) :
    ∃ i, ∀ j, i≤j → ∀ z, (Late (rate X F Y G) j z ↔ Late (formed X F Y G) j z) := by
  obtain ⟨k,hk,i,t⟩ := h
  refine ⟨i,?_⟩
  intro j ij z
  apply late.trans
  apply Iff.trans _ PrimitiveRate.late.symm
  constructor
  · rintro ⟨a,v,b,w,r,s,g,p,_,e⟩
    exact ⟨a,v,b,w,r,s,g,p,RelationalTail.pos hk (t _ _ (lower_cutoff ij r) (lower_cutoff ij g)),e⟩
  rintro ⟨a,v,b,w,r,s,g,p,o,e⟩
  exact ⟨a,v,b,w,r,s,g,p,fun bad => noLt (show b.v*a.d ≤ a.v*b.d by rw [show _ = _ from bad]; exact refl _) o,e⟩

#print axioms swap
#print axioms reverse
#print axioms late
#print axioms positive

private theorem transfer
    (e : ∃ i, ∀ j, i≤j → ∀ z, (Late A j z ↔ Late B j z)) :
    Close k Y A ↔ Close k Y B := by
  obtain ⟨i,t⟩ := e
  constructor
  · rintro ⟨j,f⟩
    exact ⟨i+j,fun x y hx hy => f x y (lower_cutoff (Nat.le_add_left _ _) hx)
      (lower_cutoff (Nat.le_add_left _ _) ((t _ (Nat.le_add_right _ _) y).mpr hy))⟩
  rintro ⟨j,f⟩
  exact ⟨i+j,fun x y hx hy => f x y (lower_cutoff (Nat.le_add_left _ _) hx)
    (lower_cutoff (Nat.le_add_left _ _) ((t _ (Nat.le_add_right _ _) y).mp hy))⟩

theorem change_side :
    Close k Y (rate X F A G) ↔ Close k Y (rate A G X F) :=
  transfer ⟨0,fun _ _ _ => late.trans (Iff.trans ⟨reverse,reverse⟩ late.symm)⟩

/-- Positive metric apartness rather than a sign choice or a bare
    denial of equality. -/
def Apart (X Y : Family) := ∃ k : Int, 0<k ∧ ¬Close k X Y

theorem direction (sx : Supply X) (cx : Cauchy X) :
    Apart X (constant x) ↔ Lower X x ∨ Upper X x := by
  constructor
  · rintro ⟨k,p,h⟩
    have t := mulPos (SignedOrderCore.positive 1) p
    have d := mulPos (SignedOrderCore.positive 1) t
    obtain ⟨i,f⟩ := cx _ d
    obtain ⟨j,g⟩ := cx _ t
    obtain ⟨z,hz⟩ := sx (i+j)
    have zi := lower_cutoff (Nat.le_add_right _ _) hz
    have zj := lower_cutoff (Nat.le_add_left _ _) hz
    by_cases l : x.d*z.d≤(2*k)*(z.v*x.d-x.v*z.d)
    · have e : Sep (2*k) x z := l
      exact .inl ⟨_,d,i,fun y hy => (RelationalTail.split e y).resolve_right (f z y zi hy)⟩
    by_cases u : z.d*x.d≤(2*k)*(x.v*z.d-z.v*x.d)
    · have e : Sep (2*k) z x := u
      exact .inr ⟨_,d,i,fun y hy => (RelationalTail.split e y).resolve_left (f y z hy zi)⟩
    apply False.elim
    apply h
    refine ⟨j,?_⟩
    rintro y w hy ⟨_,_,e⟩
    change w=x at e
    subst w
    exact ⟨fun bad => u ((RelationalTail.split bad z).resolve_left (g z y zj hy)),
      fun bad => l ((RelationalTail.split bad z).resolve_right (g y z hy zj))⟩
  rintro (⟨k,p,i,f⟩|⟨k,p,i,f⟩)
  · refine ⟨k,p,?_⟩
    rintro ⟨j,g⟩
    obtain ⟨z,hz⟩ := sx (i+j)
    exact (g z x (lower_cutoff (Nat.le_add_left _ _) hz) ⟨j,Nat.le_refl _,rfl⟩).2
      (f _ (lower_cutoff (Nat.le_add_right _ _) hz))
  refine ⟨k,p,?_⟩
  rintro ⟨j,g⟩
  obtain ⟨z,hz⟩ := sx (i+j)
  exact (g z x (lower_cutoff (Nat.le_add_left _ _) hz) ⟨j,Nat.le_refl _,rfl⟩).1
    (f _ (lower_cutoff (Nat.le_add_right _ _) hz))

variable {P : Value → Family} {a b : Value}
/-- One two-sided, center-first statement. No branch selects a direction. -/
def Limit (P : Value → Family) (a b : Value) (X M Y : Family) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ x, le a x → le x b → Apart X (constant x) → Close m X (constant x) →
      Close k Y (rate X M (constant x) (atPoint P x))

theorem criterion (sx : Supply X) (cx : Cauchy X)
    (lo : ∀ x, lt x a → Lower X x) (hi : ∀ y, lt b y → Upper X y) :
    Limit P a b X M Y ↔ MetricProbe.Limit P a b X M Y := by
  constructor
  · intro h k hk
    obtain ⟨m,p,t⟩ := h k hk
    refine ⟨m,p,?_,?_⟩
    · intro x ax lx e
      have xb : le x b := order (fun bad => RelationalTail.disjoint sx lx (hi x bad))
      exact (transfer (positive (PrimitiveRate.left lx) _ _)).mp
        (change_side.mp (t x ax xb ((direction sx cx).mpr (.inl lx)) e))
    intro x xb ux e
    have ax : le a x := order (fun bad => RelationalTail.disjoint sx (lo x bad) ux)
    exact (transfer (positive (PrimitiveRate.right ux) _ _)).mp
      (t x ax xb ((direction sx cx).mpr (.inr ux)) e)
  intro h k hk
  obtain ⟨m,p,f,g⟩ := h k hk
  refine ⟨m,p,?_⟩
  intro x ax xb sep e
  rcases (direction sx cx).mp sep with l|u
  · exact change_side.mpr ((transfer (positive (PrimitiveRate.left l) _ _)).mpr (f x ax l e))
  exact (transfer (positive (PrimitiveRate.right u) _ _)).mpr (g x xb u e)

#print axioms change_side
#print axioms direction
#print axioms criterion

variable {H : Value → Value → Prop}
def Derivative (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ L U, CutAudit.Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ X M Y, Supply X ∧ Cauchy X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      Supply M ∧ Cauchy M ∧ Supply Y ∧ Cauchy Y ∧ MetricChart.Continuous G a b X Y ∧
      (∀ x, le a x → le x b → Agree (constant x) X → Agree (atPoint P x) M) ∧
      Limit P a b X M Y

theorem derivative :
    Derivative P H a b ↔ MetricProbe.Derivative P H a b := by
  constructor <;> intro h L U c l u <;>
    obtain ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,t,j,d⟩ := h L U c l u <;>
    refine ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,t,j,?_⟩
  · exact (criterion sx cx (fun x z => (e x).1.mpr (l x z)) (fun x z => (e x).2.mpr (u x z))).mp d
  exact (criterion sx cx (fun x z => (e x).1.mpr (l x z)) (fun x z => (e x).2.mpr (u x z))).mpr d

theorem ordinary (ab : le a b) (dense : DenseGauge.Dense H a b)
    (h : Derivative P H a b) (s : EndpointTest.Supplied P a b)
    (bar : lt a b → GaugeBar.Bar a b) : GaugeOrdinary.Conclusion P H a b :=
  ZeroOrdinary.ordinary ab dense
    (PrimitiveRate.derivative (MetricProbe.derivative (derivative.mp h)) s) s bar
#print axioms derivative
#print axioms ordinary
end SignedQuotient
