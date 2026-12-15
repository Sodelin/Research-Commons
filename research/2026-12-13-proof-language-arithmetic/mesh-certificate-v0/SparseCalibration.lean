import FinitePrefixCalibration
set_option autoImplicit false
namespace SparseCalibration
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply Cauchy)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RealWindow (Span readings)
open CutHost (Point)
open CalibratedAnchorOffset (computed Calibrated)
variable {G H : Graph} {a b c d : Value} {D : Value → Prop} {E : Value → Value → Prop}

structure Site (D : Value → Prop) (a b : Value) where
  value : Value
  left : lt a value
  right : lt value b
  tested : D value

inductive Path (E : Value → Value → Prop) (D : Value → Prop) (a b : Value) :
    Site D a b → Site D a b → Prop
  | edge {x y : Site D a b} :
      (E x.value y.value ∨ E y.value x.value) → Path E D a b x y
  | step {x y z : Site D a b} :
      Path E D a b x y → (E y.value z.value ∨ E z.value y.value) → Path E D a b x z

def Connected (E : Value → Value → Prop) (D : Value → Prop) (a b : Value) :=
  ∀ x y : Site D a b, Path E D a b x y

def EdgeTests (E : Value → Value → Prop) (D : Value → Prop) (G H : Graph) (c d a b : Value) :=
  ∀ x y : Site D a b, E x.value y.value → Agree (computed G H c d x.value) (computed G H c d y.value)

theorem inhabited (ab : lt a b) (ds : DensePrefixes.DenseSites D a b) : Nonempty (Site D a b) := by
  obtain ⟨x,l,r⟩ := CutHost.dense (CutHost.embed.mpr ab)
  have ax := CutHost.embed.mp l
  have xb := CutHost.embed.mp r
  obtain ⟨t,_,_,at',tb,dt⟩ := ds x a b (weak ax) (weak xb) ax xb
  exact ⟨⟨t,at',tb,dt⟩⟩

theorem path_agreement (gc : le c a) (hd : le d a)
    (g : Integrates G c b) (h : Supply (ordinary H d b)) (e : EdgeTests E D G H c d a b)
    {x y : Site D a b} (p : Path E D a b x y) :
    Agree (computed G H c d x.value) (computed G H c d y.value) := by
  have supply (t : Site D a b) : Supply (computed G H c d t.value) :=
    CalibratedAnchorOffset.computed_supply gc hd t.left t.right g h
  induction p with
  | @edge y q =>
    cases q with
    | inl q => exact e _ _ q
    | inr q =>
      have r := e _ _ q
      exact ⟨r.2,r.1⟩
  | @step y z p q ih =>
    cases q with
    | inl q => exact NamedGraph.trans (supply y) ih (e y z q)
    | inr q =>
      have r := e z y q
      exact NamedGraph.trans (supply y) ih ⟨r.2,r.1⟩

theorem calibration (gc : le c a) (hd : le d a) (ab : lt a b)
    (g : Integrates G c b) (h : Supply (ordinary H d b)) (ds : DensePrefixes.DenseSites D a b)
    (conn : Connected E D a b) (e : EdgeTests E D G H c d a b) :
    ∃ p, lt a p ∧ lt p b ∧ D p ∧ Calibrated D G H c d a b p := by
  obtain ⟨p⟩ := inhabited ab ds
  exact ⟨p.value,p.left,p.right,p.tested,
    fun x ax xb dx=>path_agreement gc hd g h e (conn ⟨x,ax,xb,dx⟩ p)⟩

theorem recover (gc : le c a) (hd : le d a) (ab : lt a b)
    (g : Integrates G c b) (mh : FinitePrefixCalibration.Meshes H d b)
    (ds : DensePrefixes.DenseSites D a b) (conn : Connected E D a b)
    (e : EdgeTests E D G H c d a b) (bh : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  let s := (FinitePrefixCalibration.supply_iff (TubePatch.larger hd ab)).mp mh
  obtain ⟨p,ap,pb,_,cal⟩ := calibration gc hd ab g s ds conn e
  exact CalibratedAnchorOffset.repair gc hd ap pb g s cal ds bh

theorem criterion (gc : le c a) (hd : le d a) (ab : lt a b)
    (g : Integrates G c b) (mh : FinitePrefixCalibration.Meshes H d b)
    (ds : DensePrefixes.DenseSites D a b) (conn : Connected E D a b) :
    (EdgeTests E D G H c d a b ∧ LocalBoundTailRepair.BoundedNear H a b) ↔
    (Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y)) := by
  constructor
  · rintro ⟨e,bh⟩
    exact recover gc hd ab g mh ds conn e bh
  · rintro ⟨h,e⟩
    have ig := (IntrinsicNamedAddition.restrict g gc ab (refl _)).1
    have ih := (IntrinsicNamedAddition.restrict h hd ab (refl _)).1
    have all := (RationalDeterminesRepresented1100.equivalent ig ih).mpr e
    exact ⟨fun x y _=>CalibrationCharacterization.necessity gc hd y.left y.right g h all
      x.value x.left x.right x.tested, LocalBoundTailRepair.necessary ih⟩

theorem Path.append {x y z : Site D a b}
    (p : Path E D a b x y) (q : Path E D a b y z) : Path E D a b x z := by
  induction q with
  | edge h => exact .step p h
  | step _ h ih => exact .step ih h

theorem Path.reverse {x y : Site D a b} (p : Path E D a b x y) : Path E D a b y x := by
  induction p with
  | edge h => exact .edge h.symm
  | step _ h ih => exact (Path.edge h.symm).append ih

/-- Allowing trivial paths in the input does not weaken the criterion:
    strict dense sites always have another actual site, so a verified
    out-and-back walk supplies an equality test even for a site with itself. -/
theorem no_trivial_only (ab : lt a b) (ds : DensePrefixes.DenseSites D a b)
    (h : ∀ x y : Site D a b, x=y ∨ Path E D a b x y) : Connected E D a b := by
  intro x y
  cases h x y with
  | inr p => exact p
  | inl e =>
    cases e
    obtain ⟨z,xz,az,zb,dz⟩ := OffsetIntegrabilityRepair.anchor_beyond ab ds x.right
    let q : Site D a b := ⟨z,az,zb,dz⟩
    cases h x q with
    | inr p => exact p.append p.reverse
    | inl r =>
      have eq := congrArg Site.value r
      exact False.elim (noLt (show le z x.value from by rw [eq];exact refl _) (show lt x.value z from xz))

#print axioms Path.append
#print axioms Path.reverse
#print axioms no_trivial_only
#print axioms inhabited
#print axioms path_agreement
#print axioms calibration
#print axioms recover
#print axioms criterion
end SparseCalibration
