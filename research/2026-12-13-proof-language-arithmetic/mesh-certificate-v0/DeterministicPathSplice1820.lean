import DeterministicPathAppend1820
set_option autoImplicit false
namespace DeterministicPathSplice
open DeterministicJacobianPath (Band Site Edge Path ReadyOn DenseOn)
open DeterministicPathAppend (append direct_split)
open RationalDensity (Graph)
open ModulusZone (Value)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open MovingWindow (atom)
open SignedOrderCore

theorem dense_equiv {A : Band} {G H : Graph} (E : ∀ t v, G t v ↔ H t v) :
    DenseOn G A ↔ DenseOn H A := by
  have mono {G H : Graph} (E : ∀ t v, G t v → H t v) (p : DenseOn G A) : DenseOn H A := by
    intro t l r a b lt' tr
    obtain ⟨x,v,a,b,p',q,h⟩ := p t l r a b lt' tr
    exact ⟨x,v,a,b,p',q,E x v h⟩
  exact ⟨mono (fun t v=>(E t v).mp),mono (fun t v=>(E t v).mpr)⟩

theorem nested_project {A B : Band} (H : Path A B) {G : Graph} :
    DenseOn (H.nested G) A → DenseOn G B := by
  induction H with
  | single E => exact E.middle_dense
  | cons E T I => exact fun d=>I (E.middle_dense d)

theorem direct_project {A B : Band} (H : Path A B) {G : Graph} (d : DenseOn (H.direct G) A) :
    DenseOn G B :=
  nested_project H ((dense_equiv (H.flat_tags G)).mpr d)

theorem split_density {A B C : Band} (H : Path A B) (J : Path B C) {G : Graph}
    (s : DenseOn ((append H J).direct G) A) :
    DenseOn (H.direct (J.direct G)) A ∧ DenseOn (J.direct G) B := by
  have p := (dense_equiv (direct_split H J G)).mp s
  exact ⟨p,direct_project H p⟩

private theorem site_ready {A : Band} {G : Graph} (g : ReadyOn G A) (u v : Site A) :
    CalibrationCharacterization.Ready (intrinsic G u.2 v.2) :=
  IntrinsicDirectedAnchor.ready (anchor_left A.a)
    (OneSidedTagObstruction.flat_integrates (anchor_left A.a) (atom 0)) g u.2 v.2

/-- A supplied complete legal support induces actual middle support at
    any path splice. Backward integration then gives the real middle
    cut and the exact two-stage factorization without another witness
    family. -/
theorem split_exact {A B C : Band} (H : Path A B) (J : Path B C) {G : Graph}
    (g : ReadyOn G C) (s : DenseOn ((append H J).direct G) A) (u v : Site C) :
    ReadyOn (J.direct G) B ∧ ReadyOn ((append H J).direct G) A ∧
      Agree (intrinsic ((append H J).direct G) ((append H J).back u).2 ((append H J).back v).2)
        (intrinsic (J.direct G) (J.back u).2 (J.back v).2) := by
  obtain ⟨p,q⟩ := split_density H J s
  have m := (DeterministicJacobianPath.direct_exact J g q).1
  obtain ⟨r,K⟩ := DeterministicJacobianPath.direct_exact H m p
  have z := (RelationalPullComposition.integrability (fun t v=>(direct_split H J G t v).symm)).mp r
  refine ⟨m,z,?_⟩
  have o := RelationalPullComposition.intrinsic_eq (direct_split H J G) z
    ((append H J).back u).2 ((append H J).back v).2
  have cast {F G : Graph} {x y x' y' : Site A} (p : x=x') (q : y=y')
      (w : Agree (intrinsic F x.2 y.2) (intrinsic G x.2 y.2)) :
      Agree (intrinsic F x.2 y.2) (intrinsic G x'.2 y'.2) := by
    cases p
    cases q
    exact w
  exact NamedGraph.trans (site_ready r (H.back (J.back u)) (H.back (J.back v))).1
    (cast (DeterministicPathAppend.back_append H J u) (DeterministicPathAppend.back_append H J v) o)
    (K (J.back u) (J.back v))

#print axioms direct_project
#print axioms split_density
#print axioms split_exact
end DeterministicPathSplice

