import CanonicalAffineGraphComposition1550
import AffineSaturationEquivalence1540
set_option autoImplicit false
namespace ConverseAffineIntegrability
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same Sat same_trans)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RelationalTail (Late Supply)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open MovingWindow (atom)
open OrientedCut (neg)
open RealLinear (mul)
open PolynomialAffineCompiler (affine)
open CanonicalAffinePull (pull preimage)
variable {a b x y u v w r s : Value} {G : Graph} {k : Int}

theorem retag_endpoints (p : Sum G k x y w) (h : Same x a) (g : Same y b) :
    ∃ q, Sum G k a b q ∧ Same w q := by
  induction p generalizing a b with
  | leaf l n i j f =>
    exact ⟨_,.leaf (GaugeReplay.carryLt h g l) (fun z=>n (GaugeReplay.carrySep h.symm g.symm z))
      (GaugeReplay.carryLe h rfl i) (GaugeReplay.carryLe rfl g j) f,GaugeReplay.carryArea h g rfl⟩
  | join _ _ l r =>
    obtain ⟨q,p,e⟩ := l h rfl
    obtain ⟨t,z,f⟩ := r rfl g
    exact ⟨_,.join p z,GaugeReplay.carryAdd e f⟩

theorem endpoint_recode (h : Same x a) (g : Same y b) (p : Integrates G x y) :
    Integrates G a b ∧ Agree (ordinary G a b) (ordinary G x y) := by
  have match' : AffineTaggedTransport.MonotoneMatch (ordinary G a b) (ordinary G x y) := by
    intro n
    refine ⟨n,?_⟩
    rintro v ⟨j,e,t⟩
    obtain ⟨w,z,f⟩ := retag_endpoints t h.symm g.symm
    exact ⟨w,⟨j,e,z⟩,f⟩
  have f : Supply (ordinary G a b) := by
    intro n
    obtain ⟨v,j,e,t⟩ := p.1 n
    obtain ⟨w,z,_⟩ := retag_endpoints t h g
    exact ⟨w,j,e,z⟩
  have e := AffineTaggedTransport.agree_match (MixedCriterion.law p.2) match'
  exact ⟨⟨f,CleanCut.cut f (NamedGraph.trans p.1 e ⟨e.2,e.1⟩).1⟩,e⟩

def invOffset (r s : Value) := neg (mul r (RationalProgram.inv s))

private theorem inverse_pos (h : 0<s.v) : 0<(RationalProgram.inv s).v := by
  unfold RationalProgram.inv
  rw [dif_pos h]
  exact s.pos

private theorem inverse_neg (h : s.v<0) : (RationalProgram.inv s).v<0 := by
  unfold RationalProgram.inv
  have t := (gap s.v 0).mp h
  rw [Int.sub_eq_add_neg,comm 0,Int.add_zero] at t
  rw [dif_neg (noLt (weak h)),dif_pos t]
  have f : 0< -(-s.d) := by rw [Int.neg_neg]; exact s.pos
  exact (gap _ _).mpr (by rw [Int.sub_eq_add_neg,comm 0,Int.add_zero]; exact f)

private theorem assoc (x y z : Value) : mul (mul x y) z=mul x (mul y z) := by
  dsimp only [mul]
  congr 1 <;> exact slide _ _ _

private theorem cm (x y : Value) : mul x y = mul y x := by
  dsimp only [mul]
  congr 1 <;> exact timesComm _ _

private theorem unit (x : Value) : Same (mul x (atom 1)) x := by
  dsimp only [Same,mul,atom]
  rw [timesComm x.v 1,Int.one_mul,timesComm x.d 1,Int.one_mul]

private theorem scaling (x s : Value) (h : s.v≠0) :
    Same (mul (mul x s) (RationalProgram.inv s)) x := by
  rw [assoc,cm x (mul s _)]
  exact same_trans (QuadraticTiltFTC.cm (RepresentedAffineInverse.exact_inverse s h) x) ((congrArg (fun z=>Same z x) (cm x (atom 1))) ▸ unit x)

private theorem affine_congr (r s : Value) (h : Same x y) :
    Same (affine r s x) (affine r s y) :=
  GaugeReplay.carryAdd rfl (QuadraticTiltFTC.cm h s)

theorem inverse_graph (r s : Value) (G : Graph) (hn : s.v≠0) (x w : Value) :
    pull (invOffset r s) (RationalProgram.inv s) (pull r s G) x w ↔ Sat G x w := by
  have i := CanonicalAffinePull.onto r s x hn
  constructor
  · rintro ⟨m,p,⟨c,z,h,e,l⟩,q,d⟩
    have rec : Same z x := same_trans e (same_trans (affine_congr r s q) i)
    have out := same_trans d (same_trans (QuadraticTiltFTC.cm l _) (scaling c s hn))
    exact ⟨z,c,h,rec,out.symm⟩
  · rintro ⟨z,c,g,h,e⟩
    exact ⟨mul c s,preimage r s x,⟨c,z,g,same_trans h i.symm,rfl⟩,rfl,
      same_trans e.symm (scaling c s hn).symm⟩

private theorem recovers_pos (r : Value) (h : 0<s.v) (x : Value) :
    Same (preimage r s (affine r s x)) x := by
  have q := CanonicalAffinePull.onto r s (affine r s x) (fun e=>noLt (refl _) (e ▸ h))
  exact anti ((CanonicalAffinePull.le_pos (r:=r) h).mp (GaugeReplay.carryLe rfl q (refl _)))
    ((CanonicalAffinePull.le_pos (r:=r) h).mp (GaugeReplay.carryLe q rfl (refl _)))

private theorem recovers_neg (r : Value) (h : s.v<0) (x : Value) :
    Same (preimage r s (affine r s x)) x := by
  have q := CanonicalAffinePull.onto r s (affine r s x) (fun e=>noLt (refl _) (e ▸ h))
  exact anti ((CanonicalAffinePull.le_neg (r:=r) h).mp (GaugeReplay.carryLe q rfl (refl _)))
    ((CanonicalAffinePull.le_neg (r:=r) h).mp (GaugeReplay.carryLe rfl q (refl _)))

theorem positive (h : 0<s.v) :
    Integrates (pull r s G) a b ↔ Integrates G (affine r s a) (affine r s b) := by
  constructor
  · intro p
    have e := (endpoint_recode (recovers_pos r h a).symm (recovers_pos r h b).symm p).1
    have j := (CanonicalAffinePull.integral_pos (inverse_pos h) e).1
    have t := (CanonicalAffineGraphComposition.window_congr (inverse_graph r s G
      (fun q=>noLt (refl _) (q ▸ h))) j).1
    exact AffineSaturationEquivalence.exact.mp t
  · exact fun p=>(CanonicalAffinePull.integral_pos h p).1

theorem negative (h : s.v<0) :
    Integrates (pull r s G) a b ↔ Integrates G (affine r s b) (affine r s a) := by
  constructor
  · intro p
    have e := (endpoint_recode (recovers_neg r h a).symm (recovers_neg r h b).symm p).1
    have j := (CanonicalAffinePull.integral_neg (inverse_neg h) e).1
    have t := (CanonicalAffineGraphComposition.window_congr (inverse_graph r s G
      (fun q=>noLt (refl _) (q ▸ h))) j).1
    exact AffineSaturationEquivalence.exact.mp t
  · exact fun p=>(CanonicalAffinePull.integral_neg h p).1

#print axioms retag_endpoints
#print axioms endpoint_recode
#print axioms inverse_graph
#print axioms positive
#print axioms negative
end ConverseAffineIntegrability
