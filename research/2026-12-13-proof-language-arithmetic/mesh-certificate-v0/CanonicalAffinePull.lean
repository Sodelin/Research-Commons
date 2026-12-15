import AffineSaturatedTransport
import AffineOrderIsomorphism1535
set_option autoImplicit false
namespace CanonicalAffinePull
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le)
open CutAudit (lt)
open CutHost (rat less)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
open OrientedCut (neg)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (point)
open NamedGraph (Agree)
open RelationalTail (Supply)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
variable {a b r s x y : Value} {G : Graph}

def pull (r s : Value) (G : Graph) : Graph :=
  fun t w=>∃ u z,G z u ∧ Same z (affine r s t) ∧ Same w (mul u s)

theorem aliases (r s : Value) (G : Graph) : AffineSaturatedTransport.AliasMatches r s (pull r s G) G :=
  fun _ _ h=>h

def preimage (r s z : Value) : Value :=
  let u := RationalProgram.inv s
  affine (OrientedCut.neg (mul r u)) u z

private theorem pt_sym {X Y : CutHost.Point} (h : CutHost.Same X Y) : CutHost.Same Y X :=
  fun p=>⟨(h p).1.symm,(h p).2.symm⟩

private theorem pt_trans {X Y Z : CutHost.Point}
    (h : CutHost.Same X Y) (e : CutHost.Same Y Z) : CutHost.Same X Z :=
  fun p=>⟨(h p).1.trans (e p).1,(h p).2.trans (e p).2⟩

private theorem rat_same {x y : Value} (e : Same x y) : CutHost.Same (rat x) (rat y) :=
  fun _=>⟨⟨GaugeReplay.carryLt rfl e,GaugeReplay.carryLt rfl e.symm⟩,
    ⟨GaugeReplay.carryLt e rfl,GaugeReplay.carryLt e.symm rfl⟩⟩

private theorem rational_same {x y : Value} (e : CutHost.Same (rat x) (rat y)) : Same x y := by
  have a : le x y := order (fun n=>noLt (refl _) ((e y).1.mp n))
  have b : le y x := order (fun n=>noLt (refl _) ((e x).1.mpr n))
  exact anti a b

theorem onto (r s z : Value) (h : s.v≠0) : Same (affine r s (preimage r s z)) z := by
  let u := RationalProgram.inv s
  let q := OrientedCut.neg (mul r u)
  have e := RepresentedAffinePoint.rational q u z
  have p := RepresentedAffinePoint.respects r s (pt_sym e)
  have z := RepresentedAffineInverse.on_to r s (rat z) h
  exact rational_same (pt_trans (pt_sym (RepresentedAffinePoint.rational r s (preimage r s _))) (pt_trans p z))

theorem lt_pos (h : 0<s.v) : lt (affine r s x) (affine r s y) ↔ lt x y := by
  have e := AffineOrderIsomorphism.less_congr (RepresentedAffinePoint.rational r s x)
    (RepresentedAffinePoint.rational r s y)
  exact CutHost.embed.symm.trans (e.symm.trans ((AffineOrderIsomorphism.positive (r:=r) h).trans CutHost.embed))

theorem lt_neg (h : s.v<0) : lt (affine r s y) (affine r s x) ↔ lt x y := by
  have e := AffineOrderIsomorphism.less_congr (RepresentedAffinePoint.rational r s y)
    (RepresentedAffinePoint.rational r s x)
  exact CutHost.embed.symm.trans (e.symm.trans ((AffineOrderIsomorphism.negative (r:=r) h).trans CutHost.embed))

theorem le_pos (h : 0<s.v) : le (affine r s x) (affine r s y) ↔ le x y :=
  ⟨fun p=>order (fun bad=>noLt p ((lt_pos h).mpr bad)),
    fun p=>order (fun bad=>noLt p ((lt_pos h).mp bad))⟩

theorem le_neg (h : s.v<0) : le (affine r s y) (affine r s x) ↔ le x y :=
  ⟨fun p=>order (fun bad=>noLt p ((lt_neg h).mpr bad)),
    fun p=>order (fun bad=>noLt p ((lt_neg h).mp bad))⟩

theorem dense_pos (h : 0<s.v) (d : Dense G (affine r s a) (affine r s b)) :
    Dense (pull r s G) a b := by
  intro t l u at' tb lt' tu
  obtain ⟨z,w,az,zb,lz,zu,g⟩ := d (affine r s t) (affine r s l) (affine r s u)
    ((le_pos h).mpr at') ((le_pos h).mpr tb) ((lt_pos h).mpr lt') ((lt_pos h).mpr tu)
  let q := preimage r s z
  have e : Same (affine r s q) z := onto r s z (fun p=>noLt (refl _) (p ▸ h))
  exact ⟨q,mul w s,(le_pos h).mp (GaugeReplay.carryLe rfl e.symm az),
    (le_pos h).mp (GaugeReplay.carryLe e.symm rfl zb),
    (lt_pos h).mp (GaugeReplay.carryLt rfl e.symm lz),
    (lt_pos h).mp (GaugeReplay.carryLt e.symm rfl zu),w,z,g,e.symm,rfl⟩

theorem dense_neg (h : s.v<0) (d : Dense G (affine r s b) (affine r s a)) :
    Dense (pull r s G) a b := by
  intro t l u at' tb lt' tu
  obtain ⟨z,w,bz,za,uz,zl,g⟩ := d (affine r s t) (affine r s u) (affine r s l)
    ((le_neg h).mpr tb) ((le_neg h).mpr at') ((lt_neg h).mpr tu) ((lt_neg h).mpr lt')
  let q := preimage r s z
  have e : Same (affine r s q) z := onto r s z (fun p=>noLt (refl _) (p ▸ h))
  exact ⟨q,mul w s,(le_neg h).mp (GaugeReplay.carryLe e.symm rfl za),
    (le_neg h).mp (GaugeReplay.carryLe rfl e.symm bz),
    (lt_neg h).mp (GaugeReplay.carryLt e.symm rfl zl),
    (lt_neg h).mp (GaugeReplay.carryLt rfl e.symm uz),w,z,g,e.symm,rfl⟩

theorem supply_pos (h : 0<s.v) (ab : lt a b) (d : Dense G (affine r s a) (affine r s b)) :
    Supply (ordinary (pull r s G) a b) :=
  OrdinaryTag.supply.mpr ⟨ab,dense_pos h d⟩

theorem supply_neg (h : s.v<0) (ab : lt a b) (d : Dense G (affine r s b) (affine r s a)) :
    Supply (ordinary (pull r s G) a b) :=
  OrdinaryTag.supply.mpr ⟨ab,dense_neg h d⟩

theorem integral_pos (h : 0<s.v) (g : Integrates G (affine r s a) (affine r s b)) :
    Integrates (pull r s G) a b ∧ Agree (ordinary (pull r s G) a b) (ordinary G (affine r s a) (affine r s b)) := by
  obtain ⟨ab,d⟩ := OrdinaryTag.supply.mp g.1
  exact AffineSaturatedTransport.recover_pos (aliases r s G) h (supply_pos h ((lt_pos h).mp ab) d) g

theorem integral_neg (h : s.v<0) (g : Integrates G (affine r s b) (affine r s a)) :
    Integrates (pull r s G) a b ∧ Agree (ordinary (pull r s G) a b)
      (OrientedCut.reverse (ordinary G (affine r s b) (affine r s a))) := by
  obtain ⟨ab,d⟩ := OrdinaryTag.supply.mp g.1
  exact AffineSaturatedTransport.recover_neg (aliases r s G) h (supply_neg h ((lt_neg h).mp ab) d) g

#print axioms onto
#print axioms lt_pos
#print axioms lt_neg
#print axioms dense_pos
#print axioms dense_neg
#print axioms supply_pos
#print axioms supply_neg
#print axioms integral_pos
#print axioms integral_neg
end CanonicalAffinePull
