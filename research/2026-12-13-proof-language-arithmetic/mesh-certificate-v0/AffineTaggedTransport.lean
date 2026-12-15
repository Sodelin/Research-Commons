import AffineCoefficientUniqueness
set_option autoImplicit false
namespace AffineTaggedTransport
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le area)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans delta)
open EndpointMotion (add)
open RealLinear (mul)
open MovingWindow (Near)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (bounds_pos bounds_neg)
open RelationalTail (Family Late Supply Cauchy Sep)
open CalibrationCharacterization (Ready)
open NamedGraph (Agree)
open OrientedCut (neg reverse)
variable {G H : Graph} {r s x y t v : Value} {j k : Int}

def Matches (r s : Value) (H G : Graph) :=
  ∀ t w, H t w → ∃ u,G (affine r s t) u ∧ Same w (mul u s)

def Pull (r s : Value) (G : Graph) : Graph :=
  fun t w=>∃ u,G (affine r s t) u ∧ Same w (mul u s)

theorem pull_matches (r s : Value) (G : Graph) : Matches r s (Pull r s G) G :=
  fun _ _ h=>h

def FineMap (r s : Value) (k j : Int) :=
  ∀ x y,Near k x y → Near j (affine r s x) (affine r s y)

theorem scale_area (r s x y v : Value) :
    Same (area x y (mul v s)) (area (affine r s x) (affine r s y) v) := by
  dsimp only [Same,area,mul,delta,affine,add,AdjacentSplice.plus]
  have z (a b c : Int) : a+b-(a+c)=b-c := by
    rw [Int.sub_eq_add_neg,flipSum,comm a b,asc b a,←asc a,
      inverse,comm 0,Int.add_zero,←Int.sub_eq_add_neg]
  simp only [subTimes,timesSub,slide,distributeLeft,distribute,timesComm,switch]
  rw [z]

private theorem area_reverse (x y v : Value) :
    Same (area x y v) (OrientedCut.neg (area y x v)) := by
  have e (u v : Int) : u-v= -(v-u) := by
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.neg_neg,comm]
  dsimp only [Same,area,delta,OrientedCut.neg]
  rw [e (y.v*x.d) (x.v*y.d),timesComm (-_),timesNeg]
  conv =>
    lhs
    simp only [timesComm,slide,switch,timesNeg]
  conv =>
    rhs
    simp only [timesComm,slide,switch,timesNeg]

private theorem near_rect (hk : 0<k) (xy : lt x y) (s : ¬Sep k x y) : Near k x y :=
  ⟨s,fun p=>noLt (weak xy) (RelationalTail.pos hk p)⟩

theorem map_pos (m : Matches r s H G) (hs : 0<s.v) (hk : 0<k) (f : FineMap r s k j)
    (p : Sum H k x y v) :
    ∃ w,Sum G j (affine r s x) (affine r s y) w ∧ Same v w := by
  induction p with
  | @leaf x y t v xy fine xt ty tag =>
    obtain ⟨w,g,e⟩ := m t v tag
    have a := bounds_pos (r:=r) hs xt ty
    have b := PolynomialPointSubstitution.rational_pos (r:=r) xy hs
    exact ⟨_,.leaf b (f x y (near_rect hk xy fine)).1 a.1 a.2 g,
      same_trans (GaugeReplay.carryArea rfl rfl e) (scale_area r s x y w)⟩
  | join p q L R =>
    obtain ⟨v,g,e⟩ := L
    obtain ⟨u,h,f⟩ := R
    exact ⟨_,.join g h,GaugeReplay.carryAdd e f⟩

theorem map_neg (m : Matches r s H G) (hs : s.v<0) (hk : 0<k) (f : FineMap r s k j)
    (p : Sum H k x y v) :
    ∃ w,Sum G j (affine r s y) (affine r s x) w ∧ Same v (OrientedCut.neg w) := by
  induction p with
  | @leaf x y t v xy fine xt ty tag =>
    obtain ⟨w,g,e⟩ := m t v tag
    have a := bounds_neg (r:=r) hs xt ty
    have b := PolynomialPointSubstitution.rational_neg (r:=r) xy hs
    exact ⟨_,.leaf b (f x y (near_rect hk xy fine)).2 a.1 a.2 g,
      same_trans (GaugeReplay.carryArea rfl rfl e)
        (same_trans (scale_area r s x y w) (area_reverse _ _ w))⟩
  | join p q L R =>
    obtain ⟨v,g,e⟩ := L
    obtain ⟨u,h,f⟩ := R
    refine ⟨_,.join h g,?_⟩
    rw [Spike.Stack.negative,Spike.Stack.symV (OrientedCut.neg u) (OrientedCut.neg v)]
    exact GaugeReplay.carryAdd e f

theorem rational_pos (m : Matches r s H G) (hs : 0<s.v)
    (h : Integrates H x y) (g : Integrates G (affine r s x) (affine r s y)) :
    Agree (ordinary H x y) (ordinary G (affine r s x) (affine r s y)) := by
  have Hc := MixedCriterion.law h.2
  have Gc := MixedCriterion.law g.2
  apply (RelationalTail.same_iff h.1 g.1 Hc Gc).mpr
  apply JoinAudit.exact_enough h.1 g.1 Hc Gc
  intro n
  obtain ⟨m',f⟩ := RepresentedAffinePoint.modulus r s (MixedMesh.stage n) (positive n)
  let q := n+m'
  obtain ⟨v,i,p,t⟩ := h.1 q
  have fm : FineMap r s (MixedMesh.stage i) (MixedMesh.stage n) := by
    intro x y e
    have kk : MixedMesh.stage m'≤MixedMesh.stage i := by
      have rel (l i : Nat) (w : l≤i) : Int.ofNat l≤Int.ofNat i := by
        induction w with
        | refl => exact refl _
        | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
      exact orderJoin (rel _ _ (Nat.le_trans (Nat.le_add_left m' n) p)) (refl _)
    exact f x y (FiniteModulusSum.monotone (positive m') kk e)
  obtain ⟨w,u,e⟩ := map_pos m hs (positive i) fm t
  exact ⟨v,w,⟨i,Nat.le_trans (Nat.le_add_right n m') p,t⟩,⟨n,Nat.le_refl _,u⟩,e⟩

theorem rational_neg (m : Matches r s H G) (hs : s.v<0)
    (h : Integrates H x y) (g : Integrates G (affine r s y) (affine r s x)) :
    Agree (ordinary H x y) (reverse (ordinary G (affine r s y) (affine r s x))) := by
  have Hc := MixedCriterion.law h.2
  have Gc := MixedCriterion.law g.2
  have ss := OrientedCut.supply g.1
  have c := OrientedCut.cauchy Gc
  apply (RelationalTail.same_iff h.1 ss Hc c).mpr
  apply JoinAudit.exact_enough h.1 ss Hc c
  intro n
  obtain ⟨m',f⟩ := RepresentedAffinePoint.modulus r s (MixedMesh.stage n) (positive n)
  let q := n+m'
  obtain ⟨v,i,p,t⟩ := h.1 q
  have fm : FineMap r s (MixedMesh.stage i) (MixedMesh.stage n) := by
    intro x y e
    have kk : MixedMesh.stage m'≤MixedMesh.stage i := by
      have rel (l i : Nat) (w : l≤i) : Int.ofNat l≤Int.ofNat i := by
        induction w with
        | refl => exact refl _
        | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
      exact orderJoin (rel _ _ (Nat.le_trans (Nat.le_add_left m' n) p)) (refl _)
    exact f x y (FiniteModulusSum.monotone (positive m') kk e)
  obtain ⟨w,u,e⟩ := map_neg m hs (positive i) fm t
  exact ⟨v,_,⟨i,Nat.le_trans (Nat.le_add_right n m') p,t⟩,OrientedCut.late.mpr ⟨w,⟨n,Nat.le_refl _,u⟩,rfl⟩,e⟩


def MonotoneMatch (F V : Family) :=
  ∀ n, ∃ m, ∀ x, Late F m x → ∃ y,Late V n y ∧ Same x y

theorem agree_match {F V : Family} (c : Cauchy V) (h : MonotoneMatch F V) : Agree F V := by
  constructor
  · intro j hj
    obtain ⟨n,p⟩ := c j hj
    obtain ⟨m,q⟩ := h n
    refine ⟨n+m,?_⟩
    intro x y hx hy bad
    obtain ⟨z,hz,e⟩ := q x (RelationalTail.lower_cutoff (Nat.le_add_left m n) hx)
    exact p z y hz (RelationalTail.lower_cutoff (Nat.le_add_right n m) hy)
      (GaugeReplay.carrySep rfl e bad)
  · intro j hj
    obtain ⟨n,p⟩ := c j hj
    obtain ⟨m,q⟩ := h n
    refine ⟨n+m,?_⟩
    intro x y hx hy bad
    obtain ⟨z,hz,e⟩ := q y (RelationalTail.lower_cutoff (Nat.le_add_left m n) hy)
    exact p x z (RelationalTail.lower_cutoff (Nat.le_add_right n m) hx) hz
      (GaugeReplay.carrySep e rfl bad)

private theorem stage_le {i n : Nat} (p : i≤n) : MixedMesh.stage i≤MixedMesh.stage n := by
  have t : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

theorem matching_pos (p : Matches r s H G) (hs : 0<s.v) :
    MonotoneMatch (ordinary H x y) (ordinary G (affine r s x) (affine r s y)) := by
  intro n
  obtain ⟨m,f⟩ := RepresentedAffinePoint.modulus r s (MixedMesh.stage n) (positive n)
  refine ⟨m,?_⟩
  rintro v ⟨i,e,h⟩
  obtain ⟨u,g,q⟩ := map_pos p hs (positive i)
    (fun x y w=>f x y (FiniteModulusSum.monotone (positive m) (stage_le e) w)) h
  exact ⟨u,⟨n,Nat.le_refl _,g⟩,q⟩

theorem matching_neg (p : Matches r s H G) (hs : s.v<0) :
    MonotoneMatch (ordinary H x y) (reverse (ordinary G (affine r s y) (affine r s x))) := by
  intro n
  obtain ⟨m,f⟩ := RepresentedAffinePoint.modulus r s (MixedMesh.stage n) (positive n)
  refine ⟨m,?_⟩
  rintro v ⟨i,e,h⟩
  obtain ⟨u,g,q⟩ := map_neg p hs (positive i)
    (fun x y w=>f x y (FiniteModulusSum.monotone (positive m) (stage_le e) w)) h
  exact ⟨_,OrientedCut.late.mpr ⟨u,⟨n,Nat.le_refl _,g⟩,rfl⟩,q⟩

theorem recover_pos (p : Matches r s H G) (hs : 0<s.v)
    (h : Supply (ordinary H x y)) (g : Integrates G (affine r s x) (affine r s y)) :
    Integrates H x y ∧ Agree (ordinary H x y) (ordinary G (affine r s x) (affine r s y)) := by
  have q := agree_match (MixedCriterion.law g.2) (matching_pos p hs)
  exact ⟨⟨h,CleanCut.cut h (NamedGraph.trans g.1 q ⟨q.2,q.1⟩).1⟩,q⟩

theorem recover_neg (p : Matches r s H G) (hs : s.v<0)
    (h : Supply (ordinary H x y)) (g : Integrates G (affine r s y) (affine r s x)) :
    Integrates H x y ∧ Agree (ordinary H x y) (reverse (ordinary G (affine r s y) (affine r s x))) := by
  have q := agree_match (OrientedCut.cauchy (MixedCriterion.law g.2)) (matching_neg p hs)
  exact ⟨⟨h,CleanCut.cut h (NamedGraph.trans (OrientedCut.supply g.1) q ⟨q.2,q.1⟩).1⟩,q⟩

#print axioms agree_match
#print axioms matching_pos
#print axioms matching_neg
#print axioms recover_pos
#print axioms recover_neg
#print axioms scale_area
#print axioms map_pos
#print axioms map_neg
#print axioms rational_pos
#print axioms rational_neg
end AffineTaggedTransport
