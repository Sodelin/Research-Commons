import CalibrationCharacterization
set_option autoImplicit false
namespace FinitePrefixCalibration
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply Sep)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open CutHost (Point)
open RealWindow (Span readings)
open NamedGraph (Agree)
variable {G H : Graph} {a b c d p : Value} {D : Value → Prop}

def Meshes (H : Graph) (d b : Value) :=
  ∀ x, lt d x → lt x b → ∀ k : Int, 0<k →
    ∃ t, lt x t ∧ lt t b ∧ ∃ v, Sum H k d t v

private theorem width {x y : Value} (h : lt x y) : Sep (x.d*y.d) x y := by
  have p := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at p
  exact p

private theorem promote {x y : Value} {i k : Int} (hi : 0<i) (e : i≤k) (h : Sep i x y) :
    Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

theorem hit {x y v t l u : Value} {k : Int} (hk : 0<k)
    (m : Sum H k x y v) (xt : le x t) (ty : le t y)
    (lo : Sep k l t) (hi : Sep k t u) :
    ∃ q w, le x q ∧ le q y ∧ lt l q ∧ lt q u ∧ H q w := by
  induction m with
  | @leaf x y q w xy fine xq qy tag =>
    refine ⟨q,w,xq,qy,?_,?_,tag⟩
    · by_cases t : l.v*q.d<q.v*l.d
      · exact t
      · exact False.elim (fine (CutMesh.left hk (Spike.Stack.transV xq (order t))
          (CutMesh.right hk ty lo)))
    · by_cases t : q.v*u.d<u.v*q.d
      · exact t
      · exact False.elim (fine (CutMesh.right hk (Spike.Stack.transV (order t) qy)
          (CutMesh.left hk xt hi)))
  | @join x m y f g p q il ir =>
    by_cases z : t.v*m.d<m.v*t.d
    · obtain ⟨u,w,xu,um,l,u',h⟩ := il xt (weak z)
      exact ⟨u,w,xu,Spike.Stack.transV um (weak (OrdinaryTag.positive_span q)),l,u',h⟩
    · obtain ⟨u,w,mu,uy,l,u',h⟩ := ir (order z) ty
      exact ⟨u,w,Spike.Stack.transV (weak (OrdinaryTag.positive_span p)) mu,uy,l,u',h⟩

private theorem strict_inside {t l u : Value} (ab : lt a b)
    (at' : le a t) (tb : le t b) (lt' : lt l t) (tu : lt t u) :
    ∃ v, lt a v ∧ lt v b ∧ lt l v ∧ lt v u := by
  obtain ⟨l',ll,al,lu,lb⟩ : ∃ l', le l l' ∧ le a l' ∧ lt l' u ∧ lt l' b := by
    by_cases z : l.v*a.d<a.v*l.d
    · exact ⟨a,weak z,refl _,TubePatch.larger at' tu,ab⟩
    · exact ⟨l,refl _,order z,TubePatch.smaller lt' (weak tu),TubePatch.smaller lt' tb⟩
  obtain ⟨u',uu,ub,lu'⟩ : ∃ u', le u' u ∧ le u' b ∧ lt l' u' := by
    by_cases z : b.v*u.d<u.v*b.d
    · exact ⟨b,weak z,refl _,lb⟩
    · exact ⟨u,refl _,order z,lu⟩
  obtain ⟨v,lq,qu⟩ := CutHost.dense (CutHost.embed.mpr lu')
  have p := CutHost.embed.mp lq
  have q := CutHost.embed.mp qu
  exact ⟨v,TubePatch.larger al p,TubePatch.smaller q ub,TubePatch.larger ll p,TubePatch.smaller q uu⟩

theorem dense_of_meshes (db : lt d b) (h : Meshes H d b) : Dense H d b := by
  intro t p q dt tb pt tq
  obtain ⟨v,dv,vb,pv,vq⟩ := strict_inside db dt tb pt tq
  have hp := mulPos p.pos v.pos
  have hq := mulPos v.pos q.pos
  let k := p.d*v.d+v.d*q.d
  have ks := FiniteModulusSum.int_sum (p.d*v.d) (v.d*q.d) hp hq
  have hk : 0<k := tri hp ks.1
  obtain ⟨t,vt,tb',w,m⟩ := h v dv vb k hk
  obtain ⟨z,u,dz,zt,pz,zq,tag⟩ := hit hk m (weak dv) (weak vt)
    (promote hp ks.1 (width pv)) (promote hq ks.2 (width vq))
  exact ⟨z,u,dz,Spike.Stack.transV zt (weak tb'),pz,zq,tag⟩

theorem supply_iff (db : lt d b) : Meshes H d b ↔ Supply (ordinary H d b) := by
  constructor
  · exact fun h=>OrdinaryTag.supply.mpr ⟨db,dense_of_meshes db h⟩
  · intro s x dx xb k hk
    obtain ⟨t,l,r⟩ := CutHost.dense (CutHost.embed.mpr xb)
    have xt := CutHost.embed.mp l
    have tb := CutHost.embed.mp r
    have dt := TubePatch.smaller dx (weak xt)
    have e := FreeReflection.interior (OrdinaryTag.supply.mp s).2 (refl _) dt (weak tb)
      (fun _ _ _ _ f=>f)
    exact ⟨t,xt,tb,OrdinaryTag.make dt e k⟩

/-- Finite cofinally long/fine prefix meshes can replace literal ambient
    supply. Neither prior integrability of H nor any external shift name. -/
theorem criterion (gc : le c a) (hd : le d a) (ap : lt a p) (pb : lt p b)
    (g : Integrates G c b) (mh : Meshes H d b) (ds : DensePrefixes.DenseSites D a b) :
    (CalibratedAnchorOffset.Calibrated D G H c d a b p ∧ LocalBoundTailRepair.BoundedNear H a b) ↔
      (Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y)) := by
  have ab := TubePatch.smaller ap (weak pb)
  have db := TubePatch.larger hd ab
  have s := (supply_iff db).mp mh
  constructor
  · rintro ⟨e,bh⟩
    exact CalibratedAnchorOffset.repair gc hd ap pb g s e ds bh
  · rintro ⟨h,e⟩
    exact ⟨(CalibrationCharacterization.exact_criterion gc hd ap pb g h ds).mpr e,
      LocalBoundTailRepair.necessary (IntrinsicNamedAddition.restrict h hd ab (refl _)).1⟩

#print axioms hit
#print axioms dense_of_meshes
#print axioms supply_iff
#print axioms criterion
end FinitePrefixCalibration
