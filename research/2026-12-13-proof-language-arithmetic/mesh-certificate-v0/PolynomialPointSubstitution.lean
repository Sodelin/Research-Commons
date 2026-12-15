import RepresentedAffinePoint
set_option autoImplicit false
namespace PolynomialPointSubstitution
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open CutHost (Point rat)
open RealWindow (Span readings)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open NamedGraph (Agree)
open RelationalTail (Family Supply Cauchy Late)
open NamedWindowTransfer (restrict)
open RationalCancellationTransfer (image)
open CalibrationCharacterization (Ready)
open PrimitiveIncrement (difference)
open RepresentedAffinePoint (point)
open PolynomialAffineCompiler (compile affine exact_eval)
open PolynomialAffineDiagonal (integrand)
open PolynomialPrimitiveBuilder (primitive graph)
open FiniteHornerModulus (eval)
open MovingWindow (Near)
variable {a b c d r s : Value} {X Y : Point}

def P (C : Value) (cs : List Value) (x : Value) := eval x (primitive C cs)
def composed (r s C : Value) (cs : List Value) (x : Value) := eval x (compile r s (primitive C cs))

private theorem carry_near {x y u v : Value} {j : Int} (e : Same x u) (f : Same y v) (q : Near j x y) :
    Near j u v :=
  ⟨fun p=>q.1 (GaugeReplay.carrySep e.symm f.symm p),
    fun p=>q.2 (GaugeReplay.carrySep f.symm e.symm p)⟩

/-- The source evaluates on rational approximants to X, the target evaluates on
    rational approximants to the actual affine image Point. -/
theorem endpoint (cs : List Value)
    (h : ∀ x, le a x → le x b → le c (affine r s x) ∧ le (affine r s x) d) :
    Agree (image (fun x=>eval x (compile r s cs)) a b X)
      (image (fun x=>eval x cs) c d (point r s X)) := by
  have e := RepresentedAffinePoint.restricted_transport (r:=r) (s:=s)
    (a:=a) (b:=b) (c:=c) (d:=d) (X:=X)
  obtain ⟨M,m,bnd⟩ := CubicTiltFTC.major c d
  have close (j : Int) (hj : 0<j) : MetricChart.Close j
      (image (fun x=>eval x (compile r s cs)) a b X)
      (image (fun x=>eval x cs) c d (point r s X)) := by
    obtain ⟨hm,mod⟩ := FiniteHornerModulus.continuity (M:=M) m cs hj
    obtain ⟨n,near⟩ := NamedContinuity.close_of_agree e hm
    refine ⟨n,?_⟩
    rintro v w ⟨i,ni,x,⟨gx,ax,xb⟩,rfl⟩ ⟨j,nj,y,⟨gy,cy,yd⟩,rfl⟩
    have p := h x ax xb
    have sx : Late (RepresentedAffinePoint.graph r s (restrict a b X)) n (affine r s x) :=
      RepresentedAffinePoint.late.mpr ⟨x,⟨i,ni,gx,ax,xb⟩,rfl⟩
    have sy : Late (restrict c d (point r s X)) n y := ⟨j,nj,gy,cy,yd⟩
    exact carry_near (exact_eval r s x cs).symm rfl
      (mod (affine r s x) y (bnd _ p) (bnd _ ⟨cy,yd⟩) (near _ _ sx sy))
  exact ⟨fun j hj=>let ⟨n,q⟩:=close j hj;⟨n,fun x y f g=>(q x y f g).2⟩,
    fun j hj=>let ⟨n,q⟩:=close j hj;⟨n,fun y x g f=>(q x y f g).1⟩⟩

private theorem image_supply (f : Value → Value) (p : Supply (restrict a b X)) :
    Supply (image f a b X) := by
  intro n
  obtain ⟨x,i,ni,h⟩ := p n
  exact ⟨f x,i,ni,x,h,rfl⟩

private theorem image_ready (cs : List Value) (p : Supply (restrict a b X)) :
    Ready (image (fun x=>eval x cs) a b X) := by
  obtain ⟨M,m,bnd⟩ := CubicTiltFTC.major a b
  refine ⟨image_supply _ p,?_⟩
  intro j hj
  obtain ⟨hm,z⟩ := FiniteHornerModulus.continuity (M:=M) m cs hj
  obtain ⟨n,t⟩ := (RealGrid.ready X).2 _ hm
  refine ⟨n,?_⟩
  rintro u v ⟨i,ni,x,⟨gx,ax,xb⟩,rfl⟩ ⟨k,nk,y,⟨gy,ay,yb⟩,rfl⟩
  exact (z x y (bnd _ ⟨ax,xb⟩) (bnd _ ⟨ay,yb⟩)
    ⟨t y x ⟨k,nk,gy⟩ ⟨i,ni,gx⟩,t x y ⟨i,ni,gx⟩ ⟨k,nk,gy⟩⟩).2

private theorem mirror {F H : Family} (r : Agree F H) :
    Agree (OrientedCut.reverse F) (OrientedCut.reverse H) := by
  have h {U V : Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (OrientedCut.reverse V) (OrientedCut.reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h r.2,h r.1⟩

private theorem less_alias {X X' Y Y' : Point} (x : CutHost.Same X X') (y : CutHost.Same Y Y')
    (p : CutHost.less X Y) : CutHost.less X' Y' := by
  obtain ⟨q,u,l⟩ := p
  exact ⟨q,(x q).2.mp u,(y q).1.mp l⟩

theorem rational_pos (ab : lt a b) (h : 0<s.v) : lt (affine r s a) (affine r s b) :=
  CutHost.embed.mp (less_alias (RepresentedAffinePoint.rational r s a) (RepresentedAffinePoint.rational r s b)
    (RepresentedAffinePoint.preserves h (CutHost.embed.mpr ab)))

theorem rational_neg (ab : lt a b) (h : s.v<0) : lt (affine r s b) (affine r s a) :=
  CutHost.embed.mp (less_alias (RepresentedAffinePoint.rational r s b) (RepresentedAffinePoint.rational r s a)
    (RepresentedAffinePoint.reverses h (CutHost.embed.mpr ab)))

theorem positive (r s C : Value) (cs : List Value) (ab : lt a b) (h : 0<s.v) (t : Span a b X Y) :
    Agree (readings (graph (integrand r s cs)) a b X Y)
      (readings (graph cs) (affine r s a) (affine r s b) (point r s X) (point r s Y)) := by
  have g := PolynomialPrimitiveBuilder.dense (a:=a) (b:=b) (integrand r s cs)
  have k := RepresentedAffinePoint.span_pos (r:=r) g t h
  have l := PolynomialAffineDiagonal.represented_pull r s C cs ab t
  have m := PolynomialPrimitiveBuilder.represented C cs (rational_pos (r:=r) ab h) k
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply g t
  obtain ⟨tx,ty⟩ := NamedWindowTransfer.restricted_supply (PolynomialPrimitiveBuilder.dense cs) k
  have px := image_supply (composed r s C cs) sx
  have py := image_supply (composed r s C cs) sy
  have qx := image_supply (P C cs) tx
  have qy := image_supply (P C cs) ty
  have ex := endpoint (X:=X) (r:=r) (a:=a) (b:=b) (primitive C cs) (fun _=>RepresentedAffinePoint.bounds_pos h)
  have ey := endpoint (X:=Y) (r:=r) (a:=a) (b:=b) (primitive C cs) (fun _=>RepresentedAffinePoint.bounds_pos h)
  exact NamedGraph.trans (PrimitiveIncrement.supply qy qx)
    (NamedGraph.trans (PrimitiveIncrement.supply py px) l (PrimitiveIncrement.congr ey ex)) ⟨m.2,m.1⟩

theorem negative (r s C : Value) (cs : List Value) (ab : lt a b) (h : s.v<0) (t : Span a b X Y) :
    Agree (readings (graph (integrand r s cs)) a b X Y)
      (OrientedCut.reverse (readings (graph cs) (affine r s b) (affine r s a) (point r s Y) (point r s X))) := by
  have g := PolynomialPrimitiveBuilder.dense (a:=a) (b:=b) (integrand r s cs)
  have k := RepresentedAffinePoint.span_neg (r:=r) g t h
  have l := PolynomialAffineDiagonal.represented_pull r s C cs ab t
  have m := PolynomialPrimitiveBuilder.represented C cs (rational_neg (r:=r) ab h) k
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply g t
  obtain ⟨ty,tx⟩ := NamedWindowTransfer.restricted_supply (PolynomialPrimitiveBuilder.dense cs) k
  have px := image_supply (composed r s C cs) sx
  have py := image_supply (composed r s C cs) sy
  have qx := image_ready (primitive C cs) tx
  have qy := image_ready (primitive C cs) ty
  have ex := endpoint (X:=X) (r:=r) (a:=a) (b:=b) (primitive C cs) (fun _=>RepresentedAffinePoint.bounds_neg h)
  have ey := endpoint (X:=Y) (r:=r) (a:=a) (b:=b) (primitive C cs) (fun _=>RepresentedAffinePoint.bounds_neg h)
  have z := NamedGraph.trans (PrimitiveIncrement.supply qy.1 qx.1)
    (NamedGraph.trans (PrimitiveIncrement.supply py px) l (PrimitiveIncrement.congr ey ex))
    (DirectedWindowCalculus.antisymmetric_names qy qx)
  exact NamedGraph.trans (OrientedCut.supply (PrimitiveIncrement.supply qx.1 qy.1)) z (mirror ⟨m.2,m.1⟩)

#print axioms endpoint
#print axioms rational_pos
#print axioms rational_neg
#print axioms positive
#print axioms negative
end PolynomialPointSubstitution
