import LengthWeightedGrid
import GaugeJointConvergence0940
set_option autoImplicit false
namespace WidthRemainderFTC
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open AdjacentSplice (Same same_trans)
open NamedGraph (Agree constant)
open WindowSlope (area le)
open CutAudit (lt)
open MovingWindow (atom Near)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late)
open EndpointMotion (add)
open OrientedCut (neg)
open CompletedPacket (increment)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open RealWindow (Span readings)
open MixedMesh (stage)
open LengthWeightedGrid (inverse_rank required required_pos)
variable {a b x y z v M : Value} {G : Graph} {P : Value → Value}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h



private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]


inductive Cells (P : Value → Value) (G : Graph) (k : Int) (M : Value) :
    Value → Value → Value → Prop
  | leaf {x y t w} : lt x y → (¬Sep k x y) → le x t → le t y → G t w →
      le (area x y w) (add (increment P x y) (area x y M)) →
      le (increment P x y) (add (area x y w) (area x y M)) →
      Cells P G k M x y (area x y w)
  | join {x y z u v} : Cells P G k M x y u → Cells P G k M y z v →
      Cells P G k M x z (add u v)

private theorem telescopes (P : Value → Value) (x y z : Value) :
    Same (add (increment P x y) (increment P y z)) (increment P x z) := by
  change Same (add (add (P y) (OrientedCut.neg (P x))) (add (P z) (OrientedCut.neg (P y))))
    (add (P z) (OrientedCut.neg (P x)))
  rw [exchange (P y) (OrientedCut.neg (P x)) (P z) (OrientedCut.neg (P y)),
    sym (OrientedCut.neg (P x)) (OrientedCut.neg (P y)),←assoc]
  exact GaugeReplay.carryAdd (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel (P y) (P z)) rfl

theorem accumulate {k : Int} (s : Cells P G k M x y v) :
    Sum G k x y v ∧ le v (add (increment P x y) (area x y M)) ∧
      le (increment P x y) (add v (area x y M)) := by
  induction s with
  | leaf xy f xt ty g p q => exact ⟨.leaf xy f xt ty g,p,q⟩
  | join p q l r =>
    obtain ⟨ml,ll,lr⟩ := l
    obtain ⟨mr,rl,rr⟩ := r
    have lt' := both ll rl
    have gt' := both lr rr
    rw [exchange] at lt' gt'
    exact ⟨.join ml mr,GaugeReplay.carryLe rfl
      (GaugeReplay.carryAdd (telescopes _ _ _ _) (GaugeLedger.telescope _ _ _ _)) lt',
      GaugeReplay.carryLe (telescopes _ _ _ _) (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) gt'⟩

private theorem add_zero (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

private theorem move_sep {j : Int} {x e : Value} (s : Sep j x (add x e)) : Sep j (atom 0) e := by
  rw [sym x e] at s
  have r := GaugeReplay.carrySep (show Same x (add (atom 0) x) by
    rw [sym (atom 0) x];exact (add_zero x).symm) rfl s
  exact (FamilyFTC.shiftSep _ _ _ _).mp r


theorem near_total {k j : Int} (hj : 0<j) (s : Cells P G k M x y v)
    (quiet : ¬Sep j (atom 0) (area x y M)) :
    Sum G k x y v ∧ Near j v (increment P x y) := by
  obtain ⟨m,l,r⟩ := accumulate s
  exact ⟨m,fun p=>quiet (move_sep (CutMesh.right hj r p)),
    fun p=>quiet (move_sep (CutMesh.right hj l p))⟩

def Cofinal (P : Value → Value) (G : Graph) (a b : Value) :=
  ∀ x y, le a x → lt x y → le y b → ∀ (k m : Int) (_ : 0<k) (hm : 0<m),
    ∃ v, Cells P G k (inverse_rank m hm) x y v

private theorem fixed (v : Value) : RelationalTail.Supply (constant v) :=
  fun n=>⟨v,n,Nat.le_refl _,rfl⟩

private theorem fixed_cauchy (v : Value) : RelationalTail.Cauchy (constant v) := by
  intro j hj
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ b
  exact noLt (refl _) (RelationalTail.pos hj b)

theorem rational (g : Integrates G a b) (s : Cofinal P G a b) :
    RationalCancellationTransfer.RationalExact G a b (increment P) := by
  intro x y ax xy yb
  have h := (IntrinsicNamedAddition.restrict g ax xy yb).1
  have c := MixedCriterion.law h.2
  apply (RelationalTail.same_iff h.1 (fixed _) c (fixed_cauchy _)).mpr
  apply (JoinAudit.close_iff h.1 (fixed _) c (fixed_cauchy _)).mp
  intro n j hj
  obtain ⟨v,p⟩ := s x y ax xy yb (stage n) (required x y j) (positive n) (required_pos xy hj)
  obtain ⟨m,z⟩ := near_total hj p (LengthWeightedGrid.whole_small xy hj)
  exact ⟨v,increment P x y,⟨n,Nat.le_refl _,m⟩,⟨n,Nat.le_refl _,rfl⟩,z.1,z.2⟩

private theorem transfer (g : Integrates G a b) (e : RationalCancellationTransfer.RationalExact G a b (increment P))
    {X Y : Point} (xy : Span a b X Y) :
    Agree (readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) := by
  have r := RationalCancellationTransfer.represented g xy e (GaugeJointConvergence0940.joint_cauchy g xy e)
  constructor
  · intro j hj
    obtain ⟨n,h⟩ := r.1 j hj
    exact ⟨n,fun x y hx hy=>h x y hx ((RationalCancellationTransfer.difference_late P).mpr hy)⟩
  · intro j hj
    obtain ⟨n,h⟩ := r.2 j hj
    exact ⟨n,fun x y hx hy=>h x y ((RationalCancellationTransfer.difference_late P).mpr hx) hy⟩


def LocalWidth (P : Value → Value) (G : Graph) (a b : Value) :=
  ∀ m : Int, ∀ hm : 0<m, ∃ k : Int, 0<k ∧ ∀ x y t w,
    le a x → le y b → lt x y → ¬Sep k x y → le x t → le t y → G t w →
    le (area x y w) (add (increment P x y) (area x y (inverse_rank m hm))) ∧
    le (increment P x y) (add (area x y w) (area x y (inverse_rank m hm)))

private theorem annotate {k l : Int} (hk : 0<k) (kl : k≤l)
    (p : ∀ x y t w, le a x → le y b → lt x y → ¬Sep k x y → le x t → le t y → G t w →
      le (area x y w) (add (increment P x y) (area x y M)) ∧
      le (increment P x y) (add (area x y w) (area x y M)))
    (s : Sum G l x y v) (ax : le a x) (yb : le y b) : Cells P G l M x y v := by
  induction s with
  | leaf xy fine xt ty g =>
    have f := p _ _ _ _ ax yb xy
      (fun bad=>fine (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) kl))) xt ty g
    exact .leaf xy fine xt ty g f.1 f.2
  | join p q l r =>
    exact .join (l ax (trans (weak (OrdinaryTag.positive_span q)) yb))
      (r (trans ax (weak (OrdinaryTag.positive_span p))) yb)

theorem local_rational (g : Integrates G a b) (s : LocalWidth P G a b) :
    RationalCancellationTransfer.RationalExact G a b (increment P) := by
  intro x y ax xy yb
  have h := (IntrinsicNamedAddition.restrict g ax xy yb).1
  have c := MixedCriterion.law h.2
  apply (RelationalTail.same_iff h.1 (fixed _) c (fixed_cauchy _)).mpr
  apply (JoinAudit.close_iff h.1 (fixed _) c (fixed_cauchy _)).mp
  intro n j hj
  have hm := required_pos xy hj
  obtain ⟨k,hk,p⟩ := s (required x y j) hm
  obtain ⟨m,eq⟩ := oneRep hk
  change k=stage m at eq
  let i := n+m
  have ni : n≤i := Nat.le_add_right n m
  obtain ⟨v,r⟩ := OrdinaryTag.make xy (OrdinaryTag.supply.mp h.1).2 (stage i)
  have mt (m i : Nat) (h : m≤i) : stage m≤stage i := by
    have q : Int.ofNat m ≤ Int.ofNat i := by
      induction h with
      | refl => exact refl _
      | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
    exact orderJoin q (refl _)
  have le' : k≤stage i := eq.symm ▸ mt m i (Nat.le_add_left m n)
  obtain ⟨m,z⟩ := near_total hj (annotate hk le' p r ax yb) (LengthWeightedGrid.whole_small xy hj)
  exact ⟨v,increment P x y,⟨i,ni,m⟩,⟨n,Nat.le_refl _,rfl⟩,z.1,z.2⟩


theorem represented (g : Integrates G a b) (s : Cofinal P G a b)
    {X Y : Point} (xy : Span a b X Y) :
    Agree (readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) :=
  transfer g (rational g s) xy

theorem local_represented (g : Integrates G a b) (s : LocalWidth P G a b)
    {X Y : Point} (xy : Span a b X Y) :
    Agree (readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) :=
  transfer g (local_rational g s) xy

#print axioms local_represented
#print axioms local_rational
#print axioms accumulate
#print axioms near_total
#print axioms rational
#print axioms represented
end WidthRemainderFTC
