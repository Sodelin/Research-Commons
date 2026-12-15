import PolynomialIntegralScalar
set_option autoImplicit false
namespace DirectedPolynomialLinearity
open ModulusZone (Value)
open ClosureTag (Inside)
open CutHost (Point)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open NamedGraph (Agree constant)
open RelationalTail (Family Late Supply Cauchy)
open CalibrationCharacterization (Ready)
open PolynomialPrimitiveBuilder (graph)
open PolynomialIntegralLinearity (merge)
open PolynomialIntegralScalar (coefficients mapped map_ready map_agree map_late)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg reverse)
open AdjacentSplice (Same)
open PiecewiseMesh (pair assemble)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open DirectedWindowCalculus (Orientation directed pair_agree)
variable {a b : Value} {X Y : Point}

private theorem rev_ready {F : Family} (f : Ready F) : Ready (reverse F) :=
  ⟨OrientedCut.supply f.1,OrientedCut.cauchy f.2⟩

private theorem pair_ready {F H : Family} (f : Ready F) (h : Ready H) : Ready (pair F H) :=
  ⟨PiecewiseMesh.supply.mpr ⟨f.1,h.1⟩,PiecewiseMesh.close f.2 h.2⟩

private theorem exact_late {F H : Family} (f : Ready F) (h : Ready H)
    (p : ∀ n,∃ x y,Late F n x ∧ Late H n y ∧ Same x y) : Agree F H :=
  (RelationalTail.same_iff f.1 h.1 f.2 h.2).mpr (JoinAudit.exact_enough f.1 h.1 f.2 h.2 p)

private theorem mirror {F H : Family} (r : Agree F H) : Agree (reverse F) (reverse H) := by
  have h {U V : Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (reverse V) (reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h r.2,h r.1⟩

theorem reflect_pair {F H : Family} (f : Ready F) (h : Ready H) :
    Agree (reverse (pair F H)) (pair (reverse F) (reverse H)) := by
  apply exact_late (rev_ready (pair_ready f h)) (pair_ready (rev_ready f) (rev_ready h))
  intro n
  obtain ⟨x,p⟩ := f.1 n
  obtain ⟨y,q⟩ := h.1 n
  refine ⟨_,_,OrientedCut.late.mpr ⟨_,assemble p q,rfl⟩,
    assemble (OrientedCut.late.mpr ⟨x,p,rfl⟩) (OrientedCut.late.mpr ⟨y,q,rfl⟩),?_⟩
  rw [Spike.Stack.negative]
  exact rfl

theorem reflect_map (k : Value) {F : Family} (f : Ready F) :
    Agree (reverse (mapped k F)) (mapped k (reverse F)) := by
  apply exact_late (rev_ready (map_ready k f)) (map_ready k (rev_ready f))
  intro n
  obtain ⟨x,p⟩ := f.1 n
  refine ⟨_,_,OrientedCut.late.mpr ⟨_,map_late.mpr ⟨x,p,rfl⟩,rfl⟩,
    map_late.mpr ⟨_,OrientedCut.late.mpr ⟨x,p,rfl⟩,rfl⟩,?_⟩
  dsimp only [Same,OrientedCut.neg,RealLinear.mul]
  rw [timesComm (-x.v) k.v,timesNeg,timesComm k.v x.v]

private theorem zero_ready : Ready (constant (atom 0)) := by
  refine ⟨fun n=>⟨_,n,Nat.le_refl _,rfl⟩,?_⟩
  intro j hj
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ bad
  exact noLt (refl _) (RelationalTail.pos hj bad)

private theorem zero_pair :
    Agree (constant (atom 0)) (pair (constant (atom 0)) (constant (atom 0))) := by
  apply exact_late zero_ready (pair_ready zero_ready zero_ready)
  intro n
  exact ⟨_,_,⟨n,Nat.le_refl _,rfl⟩,assemble ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩,rfl⟩

private theorem zero_map (k : Value) : Agree (constant (atom 0)) (mapped k (constant (atom 0))) := by
  apply exact_late zero_ready (map_ready k zero_ready)
  intro n
  refine ⟨_,_,⟨n,Nat.le_refl _,rfl⟩,map_late.mpr ⟨_,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,?_⟩
  dsimp only [Same,RealLinear.mul,atom]
  rw [zeroTimes,zeroTimes,zeroTimes]

private theorem intrinsic_ready (C : Value) (cs : List Value) (ab : lt a b)
    (x : Inside a b X) (y : Inside a b Y) : Ready (intrinsic (graph cs) x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a) (OneSidedTagObstruction.flat_integrates (anchor_left a) _)
    (PolynomialPrimitiveBuilder.integrable C cs ab) x y

private theorem intrinsic_read (C : Value) (cs : List Value) (ab : lt a b)
    (x : Inside a b X) (y : Inside a b Y) (e : Orientation a b X Y) :
    Agree (intrinsic (graph cs) x y) (directed (graph cs) e) :=
  PaddedAnchorChart.directed_read (anchor_left a) (PolynomialPrimitiveBuilder.integrable C cs ab) x y e

theorem oriented_add (C D : Value) (cs ds : List Value) (ab : lt a b)
    (e : Orientation a b X Y) :
    Agree (directed (graph (merge cs ds)) e) (pair (directed (graph cs) e) (directed (graph ds) e)) := by
  cases e with
  | forward h => exact PolynomialIntegralLinearity.represented C D cs ds ab h
  | equal s => exact zero_pair
  | backward h =>
    have f := DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable C cs ab) (.forward h)
    have g := DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable D ds ab) (.forward h)
    exact NamedGraph.trans (rev_ready (pair_ready f g)).1
      (mirror (PolynomialIntegralLinearity.represented C D cs ds ab h)) (reflect_pair f g)

theorem oriented_scale (k C : Value) (cs : List Value) (ab : lt a b)
    (e : Orientation a b X Y) :
    Agree (directed (graph (coefficients k cs)) e) (mapped k (directed (graph cs) e)) := by
  cases e with
  | forward h => exact PolynomialIntegralScalar.represented k C cs ab h
  | equal s => exact zero_map k
  | backward h =>
    have f := DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable C cs ab) (.forward h)
    exact NamedGraph.trans (rev_ready (map_ready k f)).1
      (mirror (PolynomialIntegralScalar.represented k C cs ab h)) (reflect_map k f)

theorem add_all (C D : Value) (cs ds : List Value) (ab : lt a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (graph (merge cs ds)) x y)
      (pair (intrinsic (graph cs) x y) (intrinsic (graph ds) x y)) := by
  have f := intrinsic_ready C cs ab x y
  have g := intrinsic_ready D ds ab x y
  apply IntrinsicDirectedAnchor.orientation_eliminate
    (intrinsic_ready (add C D) (merge cs ds) ab x y) (pair_ready f g) x y
  intro s
  have p := intrinsic_read (add C D) (merge cs ds) ab x y s
  have q := intrinsic_read C cs ab x y s
  have r := intrinsic_read D ds ab x y s
  have dA := DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable (add C D) (merge cs ds) ab) s
  have dB := DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable C cs ab) s
  have dC := DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable D ds ab) s
  exact NamedGraph.trans (pair_ready dB dC).1 (NamedGraph.trans dA.1 p (oriented_add C D cs ds ab s))
    (pair_agree ⟨q.2,q.1⟩ ⟨r.2,r.1⟩)

theorem scale_all (k C : Value) (cs : List Value) (ab : lt a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (graph (coefficients k cs)) x y) (mapped k (intrinsic (graph cs) x y)) := by
  have f := intrinsic_ready C cs ab x y
  apply IntrinsicDirectedAnchor.orientation_eliminate (intrinsic_ready (RealLinear.mul C k) (coefficients k cs) ab x y)
    (map_ready k f) x y
  intro s
  have p := intrinsic_read (RealLinear.mul C k) (coefficients k cs) ab x y s
  have q := intrinsic_read C cs ab x y s
  have dA := DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable (RealLinear.mul C k) (coefficients k cs) ab) s
  have dB := DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable C cs ab) s
  exact NamedGraph.trans (map_ready k dB).1 (NamedGraph.trans dA.1 p (oriented_scale k C cs ab s))
    (map_agree k ⟨q.2,q.1⟩)

theorem combination (k l C D : Value) (cs ds : List Value) (ab : lt a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (graph (merge (coefficients k cs) (coefficients l ds))) x y)
      (pair (mapped k (intrinsic (graph cs) x y)) (mapped l (intrinsic (graph ds) x y))) := by
  have f := intrinsic_ready (RealLinear.mul C k) (coefficients k cs) ab x y
  have g := intrinsic_ready (RealLinear.mul D l) (coefficients l ds) ab x y
  exact NamedGraph.trans (pair_ready f g).1
    (add_all (RealLinear.mul C k) (RealLinear.mul D l) (coefficients k cs) (coefficients l ds) ab x y)
    (pair_agree (scale_all k C cs ab x y) (scale_all l D ds ab x y))

#print axioms combination
#print axioms reflect_pair
#print axioms reflect_map
#print axioms oriented_add
#print axioms oriented_scale
#print axioms add_all
#print axioms scale_all
end DirectedPolynomialLinearity
