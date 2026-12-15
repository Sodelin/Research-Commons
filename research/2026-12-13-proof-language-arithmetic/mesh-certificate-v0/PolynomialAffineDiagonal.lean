import PolynomialAffineSecant
set_option autoImplicit false
namespace PolynomialAffineDiagonal
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RealLinear (mul)
open MovingWindow (Near)
open CutAudit (lt)
open WindowOscillation (InWindow)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open FiniteHornerSecant (secant)
open PolynomialAffineCompiler (affine compile)
open GaugeBalls (low high)

private theorem self_near (x : Value) {k : Int} (hk : 0<k) : Near k x x := by
  have p : ¬Sep k x x := fun b=>noLt (refl _) (RelationalTail.pos hk b)
  exact ⟨p,p⟩

private theorem swapped {x y : Value} {k : Int} (n : Near k x y) : Near k y x := ⟨n.2,n.1⟩

private theorem window {x y : Value} (n : Near 1 y x) :
    InWindow y (low x 1 (positive 0)) (high x 1 (positive 0)) := by
  have t := (GaugeBalls.interval (positive 0)).mpr n
  exact ⟨weak t.1,weak t.2⟩

private theorem advance (x : Value) {k : Int} (hk : 0<k) : ∃ y,lt x y ∧ Near k x y := by
  have e := (GaugeBalls.interval hk).mpr (self_near x hk)
  obtain ⟨y,p,q⟩ := CutHost.dense (CutHost.embed.mpr e.2)
  have xy := CutHost.embed.mp p
  have yh := CutHost.embed.mp q
  have t := (GaugeBalls.interval hk).mp ⟨TubePatch.smaller e.1 (weak xy),yh⟩
  exact ⟨y,xy,swapped t⟩

private theorem translate {x y : Value} {k : Int} (r : Value) (n : Near k x y) :
    Near k (add r x) (add r y) := by
  rw [Spike.Stack.symV r x,Spike.Stack.symV r y]
  exact ⟨fun q=>n.1 ((FamilyFTC.shiftSep _ _ _ _).mp q),
    fun q=>n.2 ((FamilyFTC.shiftSep _ _ _ _).mp q)⟩

private theorem carry_near {x y u v : Value} {k : Int} (hx : Same x u) (hy : Same y v) (n : Near k x y) :
    Near k u v :=
  ⟨fun p=>n.1 (GaugeReplay.carrySep hx.symm hy.symm p),
    fun p=>n.2 (GaugeReplay.carrySep hy.symm hx.symm p)⟩

theorem diagonal (r s x : Value) (cs : List Value) :
    Same (secant x x (compile r s cs)) (mul (secant (affine r s x) (affine r s x) cs) s) := by
  apply CanonicalSecant.near_same
  intro j hj
  have h2 : 0<2*j := mulPos (positive 1) hj
  let z := affine r s x
  let lx := low x 1 (positive 0)
  let ux := high x 1 (positive 0)
  let lz := low z 1 (positive 0)
  let uz := high z 1 (positive 0)
  obtain ⟨i,modC⟩ := HornerPacket.modulus (compile r s cs) lx ux (2*j) h2
  obtain ⟨q,scaleF⟩ := FiniteScalarModulus.scalar s (2*j) h2
  let qi := Int.ofNat q+1
  have hq : 0<qi := positive q
  obtain ⟨u,modF⟩ := HornerPacket.modulus cs lz uz qi hq
  let ui := Int.ofNat u+1
  have hu : 0<ui := positive u
  obtain ⟨v,scaleZ⟩ := FiniteScalarModulus.scalar s ui hu
  let ii := Int.ofNat i+1
  let vi := Int.ofNat v+1
  have hi : 0<ii := positive i
  have hv : 0<vi := positive v
  let k := ii+vi
  have bounds := FiniteModulusSum.int_sum ii vi hi hv
  have hk : 0<k := tri hi bounds.1
  obtain ⟨y,xy,nearK⟩ := advance x hk
  have nearI := FiniteModulusSum.monotone hi bounds.1 nearK
  have nearV := FiniteModulusSum.monotone hv bounds.2 nearK
  have nearU : Near ui z (affine r s y) := translate r (scaleZ x y nearV)
  have wx : InWindow x lx ux := window (self_near x (positive 0))
  have wy : InWindow y lx ux := window (swapped (FiniteModulusSum.monotone (positive 0)
    (show (1:Int)≤ii from hi) nearI))
  have wz : InWindow z lz uz := window (self_near z (positive 0))
  have ww : InWindow (affine r s y) lz uz := window (swapped (FiniteModulusSum.monotone (positive 0)
    (show (1:Int)≤ui from hu) nearU))
  have adapted : Near (2*j) (secant x x (compile r s cs)) (secant x y (compile r s cs)) :=
    modC x x x y wx wx wx wy (self_near x hi) nearI
  have core : Near qi (secant z z cs) (secant z (affine r s y) cs) :=
    modF z z z (affine r s y) wz wz wz ww (self_near z hu) nearU
  have scaled := scaleF _ _ core
  have ex := PolynomialAffineSecant.strict_secant r s x y cs xy
  exact TubeAtlas.near_join adapted (carry_near ex.symm rfl (swapped scaled))


def integrand (r s : Value) (cs : List Value) : List Value :=
  PolynomialIntegralScalar.coefficients s (compile r s cs)

theorem pull_eval (r s x : Value) (cs : List Value) :
    Same (FiniteHornerModulus.eval x (integrand r s cs))
      (mul (FiniteHornerModulus.eval (affine r s x) cs) s) :=
  same_trans (PolynomialIntegralScalar.eval_scale x s _)
    (QuadraticTiltFTC.cm (PolynomialAffineCompiler.exact_eval r s x cs) s)

theorem pull_diagonal (r s x C : Value) (cs : List Value) :
    Same (secant x x (compile r s (PolynomialPrimitiveBuilder.primitive C cs)))
      (FiniteHornerModulus.eval x (integrand r s cs)) :=
  same_trans (diagonal r s x _)
    (same_trans (QuadraticTiltFTC.cm (PolynomialPrimitiveBuilder.diagonal (affine r s x) C cs) s)
      (pull_eval r s x cs).symm)

def raw_packet (cs : List Value) (a b : Value) : WindowPacket.Packet a b where
  val := fun x=>FiniteHornerModulus.eval x cs
  sec := fun x y=>secant x y cs
  respect := HornerPacket.eval_same cs
  diagonal := fun e=>HornerPacket.secant_same cs e e
  change := fun x y _ _=>FiniteHornerSecant.exact_change x y cs
  modulus := HornerPacket.modulus cs a b

theorem pull_certificate (a b r s C : Value) (cs : List Value) :
    let P := fun x=>FiniteHornerModulus.eval x (compile r s (PolynomialPrimitiveBuilder.primitive C cs))
    WidthRemainderFTC.LocalWidth P (PolynomialPrimitiveBuilder.graph (integrand r s cs)) a b :=
  PacketWidthFTC.width_local (raw_packet (compile r s (PolynomialPrimitiveBuilder.primitive C cs)) a b)
    (fun x _ _ e=>same_trans (pull_diagonal r s x C cs) e)

theorem represented_pull {a b : Value} (r s C : Value) (cs : List Value) (ab : lt a b)
    {X Y : CutHost.Point} (t : RealWindow.Span a b X Y) :
    let P := fun x=>FiniteHornerModulus.eval x (compile r s (PolynomialPrimitiveBuilder.primitive C cs))
    NamedGraph.Agree (RealWindow.readings (PolynomialPrimitiveBuilder.graph (integrand r s cs)) a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) :=
  WidthRemainderFTC.local_represented ((PolynomialPrimitiveBuilder.integrable C (integrand r s cs) ab))
    (pull_certificate a b r s C cs) t

#print axioms diagonal
#print axioms pull_eval
#print axioms pull_diagonal
#print axioms pull_certificate
#print axioms represented_pull
end PolynomialAffineDiagonal
