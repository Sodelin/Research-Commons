import TubeForward
set_option autoImplicit false
namespace TubeSlope
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (less rat)
open RealGrid (Partition)
variable {A B : Point} {i j : Int}

private theorem separate (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

-- Finite propagation: from the left, one either sees an interior tag
-- or is still strictly left of the marker at the end of the partition.
theorem sweep (d : Solid H a b k X Y S) (hk : 0<k) (xr : X.U r)
    (pl : lt p l) (lr : Sep k l r) (ru : Sep k r u) (uq : lt u q) :
    Y.U r ∨ ∃ T Z : Point, T.L p ∧ T.U q ∧ TubeFTC.Exact H a b T Z := by
  induction d with
  | @leaf A B T Z o f g h =>
    obtain ⟨x,y,ax,byq,short⟩ := f
    rcases T.core.locate _ _ pl with tp|tl
    · rcases T.core.locate _ _ uq with tu|tq
      · have xr' := CutAudit.separated A.core ax xr
        have uy := CutAudit.separated T.core tu (g.2 _ byq)
        exact False.elim (short (CutMesh.left hk (weak xr') (CutMesh.right hk (weak uy) ru)))
      exact .inr ⟨T,Z,tp,tq,h⟩
    have xl := CutAudit.separated T.core (g.1 _ ax) tl
    have yr : le y r := order (fun ry =>
      short (CutMesh.left hk (weak xl) (CutMesh.right hk (weak ry) lr)))
    exact .inl (CutAudit.up B.core yr byq)
  | join _ _ l r =>
    rcases l xr with z|z
    · exact r z
    exact .inr z

theorem interior_tag (s : Supply (solid H a b A B))
    (ap : A.U p) (pq : lt p q) (bq : B.L q) :
    ∃ T Z : Point, T.L p ∧ T.U q ∧ TubeFTC.Exact H a b T Z := by
  obtain ⟨r,pr,rq⟩ := (rat q).core.left p pq
  obtain ⟨l,pl,lr⟩ := (rat r).core.left p pr
  obtain ⟨u,ru,uq⟩ := (rat q).core.left r rq
  have i := mulPos l.pos r.pos
  have j := mulPos r.pos u.pos
  obtain ⟨m,e⟩ := oneRep i
  obtain ⟨n,f⟩ := oneRep j
  obtain ⟨_,k,h,S,g,_⟩ := s (m+n)
  have g₁ : l.d*r.d ≤ stage k := e.symm ▸ stageLe (Nat.le_trans (Nat.le_add_right _ _) h)
  have g₂ : r.d*u.d ≤ stage k := f.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) h)
  exact (sweep g (positive _) (CutAudit.up A.core (weak pr) ap) pl
    (promote i g₁ (separate lr)) (promote j g₂ (separate ru)) uq).resolve_left
      (B.core.apart _ (CutAudit.down B.core (weak rq) bq))


theorem retag (s : Supply (solid H a b A B)) (t : Partition G a b k X Y S)
    (left : ∀ p, X.U p → A.U p) (right : ∀ q, Y.L q → B.L q) :
    ∃ R, Solid H a b k X Y R := by
  induction t with
  | @leaf X Y _ _ xy f _ _ =>
    obtain ⟨z,xz,yz⟩ := xy
    obtain ⟨p,pz,xp⟩ := X.core.right z xz
    obtain ⟨T,Z,tp,tz,e⟩ := interior_tag s (left _ xp) pz (right _ yz)
    exact ⟨_,.leaf (T:=T) ⟨z,xz,yz⟩ f
      ⟨fun _ l => CutAudit.down T.core (weak (CutAudit.separated X.core l xp)) tp,
       fun _ u => CutAudit.up T.core (weak (CutAudit.separated Y.core yz u)) tz⟩ e⟩
  | @join X Y Z _ _ l r f g =>
    obtain ⟨p,xp,yp⟩ := GridReadout.ordered l
    obtain ⟨q,yq,zq⟩ := GridReadout.ordered r
    obtain ⟨_,L⟩ := f left (fun _ u =>
      right _ (CutAudit.down Z.core (weak (CutAudit.separated Y.core u yq)) zq))
    obtain ⟨_,R⟩ := g (fun _ v =>
      left _ (CutAudit.up X.core (weak (CutAudit.separated Y.core yp v)) xp)) right
    exact ⟨_,.join L R⟩

theorem supply (s : Supply (solid H a b (rat a) (rat b))) (e : Span a b X Y) :
    Supply (solid H a b X Y) := by
  intro n
  have h : Dense (fun _ _ => True) a b :=
    fun x _ _ ax xb px xq => ⟨x,x,ax,xb,px,xq,True.intro⟩
  obtain ⟨_,p⟩ := RealWindow.every h e n
  have left (t : Value) (u : X.U t) : lt a t := by
    obtain ⟨v,vt,xv⟩ := X.core.right t u
    have av : le a v := order (fun z => X.core.apart _ (e.1 _ z) xv)
    exact (show (rat t).L a from CutAudit.down (rat t).core av vt)
  have right (t : Value) (u : Y.L t) : lt t b := by
    obtain ⟨v,tv,yv⟩ := Y.core.left t u
    have vb : le v b := order (fun z => Y.core.apart _ yv (e.2.2 _ z))
    exact CutAudit.up (rat t).core vb tv
  obtain ⟨R,r⟩ := retag s p left right
  obtain ⟨v,g⟩ := GridReadout.possible (TubeFTC.realize r (positive n)) (positive n)
  exact ⟨v,n,Nat.le_refl _,R,r,g⟩

#print axioms sweep
#print axioms interior_tag
#print axioms retag
#print axioms supply
end TubeSlope
