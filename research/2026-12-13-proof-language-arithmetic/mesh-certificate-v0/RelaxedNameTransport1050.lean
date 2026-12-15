import NamedCompletedSeams
set_option autoImplicit false
namespace RelaxedNameTransport1050
open ModulusZone (Value)
open RelationalTail (Family Late Supply lower_cutoff)
open NamedGraph (Agree)
open MovingWindow (Near)
open NamedCompletedSeams (Anchor)
open SignedOrderCore PairArithmetic

/-- A name can be replaced, without choosing a representative, at twice
    the tolerance. Supply of the original prevents a vacuous anchor. -/
theorem anchor_transport {L M : Family} (s : Supply L) (e : Agree L M)
    {k : Int} (hk : 0<k) {w : Value} (a : Anchor (2*k) L w) :
    Anchor k M w := by
  obtain ⟨m,p⟩ := a
  obtain ⟨n,q⟩ := NamedContinuity.close_of_agree e (mulPos (positive 1) hk)
  obtain ⟨z,Z⟩ := s (m+n)
  exact ⟨n,fun y Y=>TubeAtlas.near_join
    (p z (lower_cutoff (Nat.le_add_right m n) Z))
    (q z y (lower_cutoff (Nat.le_add_left n m) Z) Y)⟩

/-- At the same precision no shrinking is needed if the name already
    agrees exactly pointwise with a suitable late tail, here modeled by
    literal inclusion of its late observations. -/
theorem anchor_reflect {L M : Family}
    (e : ∀ n, ∃ m, ∀ y, Late M m y → Late L n y)
    {k : Int} {w : Value} (a : Anchor k L w) : Anchor k M w := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,q⟩ := e n
  exact ⟨m,fun y p=>h y (q y p)⟩

/-- If two readouts anchor two agreeing names, they can be checked
    directly against one another, without a limiting value. -/
theorem anchor_pair {L M : Family} (s : Supply L) (t : Supply M) (e : Agree L M)
    {k : Int} (hk : 0<k) {v w : Value}
    (a : Anchor (2*(2*k)) L v) (b : Anchor (2*k) M w) : Near k v w := by
  obtain ⟨n,p⟩ := anchor_transport s e (mulPos (positive 1) hk) a
  obtain ⟨m,q⟩ := b
  obtain ⟨z,Z⟩ := t (n+m)
  have D := q z (lower_cutoff (Nat.le_add_left m n) Z)
  exact TubeAtlas.near_join (p z (lower_cutoff (Nat.le_add_right n m) Z)) ⟨D.2,D.1⟩

open CutHost (Point)
open CutAudit (lt)
open WindowSlope (le)
open MixedMesh (stage)
open NamedCompletedSeams (completed Supplied)

private theorem stage_monotone {i r : Nat} (h : i≤r) : stage i≤stage r := by
  have q : Int.ofNat i ≤ Int.ofNat r := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin q (refl _)

/-- Every sufficiently late completed observation survives a change of
    equivalent local names, literally as the same value. This requires no
    graph, density, or calculus hypotheses. -/
theorem completed_refinement {a b : Value} {X Y : Point}
    {L M : Value → Value → Family} (s : Supplied a b L)
    (e : ∀ x y, le a x → lt x y → le y b → Agree (L x y) (M x y)) :
    ∀ n, ∃ m, ∀ z, Late (completed a b X Y L) m z → Late (completed a b X Y M) n z := by
  intro n
  obtain ⟨r,hr⟩ := oneRep (mulPos (positive 1) (positive n))
  change 2*stage n=stage r at hr
  refine ⟨n+r,?_⟩
  rintro z ⟨i,I,x,y,lx,ly,xy,j,A⟩
  have ni := Nat.le_trans (Nat.le_add_right n r) I
  have ri := Nat.le_trans (Nat.le_add_left r n) I
  have ax : le a x := by obtain ⟨_,_,_,p⟩ := lx; exact p.1
  have yb : le y b := by obtain ⟨_,_,_,p⟩ := ly; exact p.2
  have smaller : Anchor (2*stage n) (L x y) z :=
    ⟨j,fun w W=>FiniteModulusSum.monotone (mulPos (positive 1) (positive n))
      (hr ▸ stage_monotone ri) (A w W)⟩
  exact ⟨n,Nat.le_refl _,x,y,lower_cutoff ni lx,lower_cutoff ni ly,xy,
    anchor_transport (s x y ax xy yb) (e x y ax xy yb) (positive n) smaller⟩

/-- Under supply on both sides, refinement is mutual, and can therefore
    be used for exact transfer of all late-observation tests. -/
theorem completed_mutual {a b : Value} {X Y : Point}
    {L M : Value → Value → Family} (s : Supplied a b L) (t : Supplied a b M)
    (e : ∀ x y, le a x → lt x y → le y b → Agree (L x y) (M x y)) :
    (∀ n, ∃ m, ∀ z, Late (completed a b X Y L) m z → Late (completed a b X Y M) n z) ∧
    (∀ n, ∃ m, ∀ z, Late (completed a b X Y M) m z → Late (completed a b X Y L) n z) :=
  ⟨completed_refinement s e,completed_refinement t (fun x y ax xy yb=>
    let p := e x y ax xy yb
    ⟨p.2,p.1⟩)⟩

open RelationalTail (Cauchy Lower Upper)

theorem completed_cuts {a b : Value} {X Y : Point}
    {L M : Value → Value → Family} (s : Supplied a b L) (t : Supplied a b M)
    (e : ∀ x y, le a x → lt x y → le y b → Agree (L x y) (M x y)) (p : Value) :
    (Lower (completed a b X Y L) p ↔ Lower (completed a b X Y M) p) ∧
    (Upper (completed a b X Y L) p ↔ Upper (completed a b X Y M) p) := by
  have r := completed_mutual (X:=X) (Y:=Y) s t e
  constructor <;> constructor
  · rintro ⟨k,K,n,g⟩
    obtain ⟨m,h⟩ := r.2 n
    exact ⟨k,K,m,fun x X'=>g x (h x X')⟩
  · rintro ⟨k,K,n,g⟩
    obtain ⟨m,h⟩ := r.1 n
    exact ⟨k,K,m,fun x X'=>g x (h x X')⟩
  · rintro ⟨k,K,n,g⟩
    obtain ⟨m,h⟩ := r.2 n
    exact ⟨k,K,m,fun x X'=>g x (h x X')⟩
  · rintro ⟨k,K,n,g⟩
    obtain ⟨m,h⟩ := r.1 n
    exact ⟨k,K,m,fun x X'=>g x (h x X')⟩

theorem completed_agree_of_cauchy {a b : Value} {X Y : Point}
    {L M : Value → Value → Family} (t : Supplied a b M)
    (e : ∀ x y, le a x → lt x y → le y b → Agree (M x y) (L x y))
    (c : Cauchy (completed a b X Y L)) :
    Agree (completed a b X Y L) (completed a b X Y M) := by
  have r := completed_refinement (X:=X) (Y:=Y) t e
  constructor <;> intro k K <;> obtain ⟨n,p⟩ := c k K <;> obtain ⟨m,h⟩ := r n
  · exact ⟨n+m,fun x y X' Y'=>p x y (lower_cutoff (Nat.le_add_right n m) X')
      (h y (lower_cutoff (Nat.le_add_left m n) Y'))⟩
  · exact ⟨n+m,fun x y X' Y'=>p x y (h x (lower_cutoff (Nat.le_add_left m n) X'))
      (lower_cutoff (Nat.le_add_right n m) Y')⟩

#print axioms completed_cuts
#print axioms completed_agree_of_cauchy
#print axioms completed_refinement
#print axioms completed_mutual
#print axioms anchor_transport
#print axioms anchor_reflect
#print axioms anchor_pair
end RelaxedNameTransport1050
