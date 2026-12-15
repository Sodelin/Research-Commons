import IntervalLocalTiles
set_option autoImplicit false
namespace TiledRateBudget
open ModulusZone (Value)
open CutAudit (lt)
open WindowSlope (le area)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Below Late Sep lower_cutoff)
open NamedGraph (Agree constant)
open PiecewiseMesh (pair assemble)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open EndpointMotion (add)
open MixedMesh (stage)
open RationalDensity (Graph)
open AdjacentSplice (Same)
variable {G H : Graph} {a b x y z e f M : Value}

def Budget (e : Value) (L R : Family) :=
  Below L (pair R (constant e)) ∧ Below R (pair L (constant e))

private theorem sp (d : Value) : Supply (constant d) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
private theorem cp (d : Value) : Cauchy (constant d) := by
  intro j hj
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ e
  exact noLt (refl _) (RelationalTail.pos hj e)

private theorem pull {U V : Family} {n : Nat} {w : Value} (h : Late (pair U V) n w) :
    ∃ x y, Late U n x ∧ Late V n y ∧ w=add x y := by
  obtain ⟨_,p,x,y,hx,hy,rfl⟩ := h
  exact ⟨x,y,lower_cutoff p hx,lower_cutoff p hy,rfl⟩

private theorem chain {F G H : Family} (s : Supply G) (p : Below F G) (q : Below G H) : Below F H := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  obtain ⟨y,l⟩ := s (i+k)
  refine ⟨i+k,?_⟩
  intro x z hx hz e
  exact (RelationalTail.split e y).elim
    (g y z (lower_cutoff (Nat.le_add_left k i) l) (lower_cutoff (Nat.le_add_left k i) hz))
    (f x y (lower_cutoff (Nat.le_add_right i k) hx) (lower_cutoff (Nat.le_add_right i k) l))

theorem pair_below {L R U V : Family} (p : Below L R) (q : Below U V) :
    Below (pair L U) (pair R V) := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  refine ⟨i+k,?_⟩
  intro z w hz hw bad
  obtain ⟨x,u,hx,hu,rfl⟩ := pull hz
  obtain ⟨y,v,hy,hv,rfl⟩ := pull hw
  cases RelationalTail.split bad (add x v) with
  | inl e =>
    exact f x y (lower_cutoff (Nat.le_add_right i k) hx)
      (lower_cutoff (Nat.le_add_right i k) hy) ((FamilyFTC.shiftSep _ _ _ _).mp e)
  | inr e =>
    rw [Spike.Stack.symV x v,Spike.Stack.symV x u] at e
    exact g u v (lower_cutoff (Nat.le_add_left k i) hu)
      (lower_cutoff (Nat.le_add_left k i) hv) ((FamilyFTC.shiftSep _ _ _ _).mp e)

private theorem recode {e f : Value} (h : Same e f) : Below (constant e) (constant f) := by
  intro j hj
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ p
  exact noLt (refl _) (RelationalTail.pos hj (GaugeReplay.carrySep h.symm rfl p))

private theorem regroup {L R : Family} (s : Supply L) (t : Supply R) (l : Cauchy L) (r : Cauchy R) :
    Agree (pair (pair L (constant e)) (pair R (constant f))) (pair (pair L R) (constant (add e f))) := by
  have sl := PiecewiseMesh.supply.mpr ⟨s,sp e⟩
  have sr := PiecewiseMesh.supply.mpr ⟨t,sp f⟩
  have a := PiecewiseMesh.supply.mpr ⟨sl,sr⟩
  have b := PiecewiseMesh.supply.mpr ⟨PiecewiseMesh.supply.mpr ⟨s,t⟩,sp (add e f)⟩
  have ca := PiecewiseMesh.close (PiecewiseMesh.close l (cp e)) (PiecewiseMesh.close r (cp f))
  have cb := PiecewiseMesh.close (PiecewiseMesh.close l r) (cp (add e f))
  apply (RelationalTail.same_iff a b ca cb).mpr
  apply JoinAudit.exact_enough a b ca cb
  intro n
  obtain ⟨x,hx⟩ := s n
  obtain ⟨y,hy⟩ := t n
  refine ⟨_,_,assemble (assemble hx ⟨n,Nat.le_refl _,rfl⟩) (assemble hy ⟨n,Nat.le_refl _,rfl⟩),
    assemble (assemble hx hy) ⟨n,Nat.le_refl _,rfl⟩,?_⟩
  rw [Spike.Stack.exchange]

private theorem join_names (g : Integrates G a b) (ax : le a x) (xy : lt x y)
    (yz : lt y z) (zb : le z b) :
    Agree (pair (ordinary G x y) (ordinary G y z)) (ordinary G x z) := by
  have xz := TubePatch.smaller xy (weak yz)
  have l := (IntrinsicNamedAddition.restrict g ax xy (Spike.Stack.transV (weak yz) zb)).1
  have r := (IntrinsicNamedAddition.restrict g (Spike.Stack.transV ax (weak xy)) yz zb).1
  have w := (IntrinsicNamedAddition.restrict g ax xz zb).1
  let s := PiecewiseMesh.supply.mpr ⟨l.1,r.1⟩
  let c := PiecewiseMesh.close (MixedCriterion.law l.2) (MixedCriterion.law r.2)
  apply (RelationalTail.same_iff s w.1 c (MixedCriterion.law w.2)).mpr
  apply JoinAudit.exact_enough s w.1 c (MixedCriterion.law w.2)
  intro n
  obtain ⟨u,p⟩ := OrdinaryTag.make xy (OrdinaryTag.supply.mp l.1).2 (stage n)
  obtain ⟨v,q⟩ := OrdinaryTag.make yz (OrdinaryTag.supply.mp r.1).2 (stage n)
  exact ⟨_,_,assemble ⟨n,Nat.le_refl _,p⟩ ⟨n,Nat.le_refl _,q⟩,⟨n,Nat.le_refl _,.join p q⟩,rfl⟩

theorem splice (g : Integrates G a b) (h : Integrates H a b) (ax : le a x) (xy : lt x y)
    (yz : lt y z) (zb : le z b)
    (l : Budget e (ordinary G x y) (ordinary H x y))
    (r : Budget f (ordinary G y z) (ordinary H y z)) :
    Budget (add e f) (ordinary G x z) (ordinary H x z) := by
  have U := join_names g ax xy yz zb
  have V := join_names h ax xy yz zb
  have helper {J K : Graph} (j : Integrates J a b) (k : Integrates K a b)
      (je : Agree (pair (ordinary J x y) (ordinary J y z)) (ordinary J x z))
      (ke : Agree (pair (ordinary K x y) (ordinary K y z)) (ordinary K x z))
      (l : Below (ordinary J x y) (pair (ordinary K x y) (constant e)))
      (r : Below (ordinary J y z) (pair (ordinary K y z) (constant f))) :
      Below (ordinary J x z) (pair (ordinary K x z) (constant (add e f))) := by
    have jx := (IntrinsicNamedAddition.restrict j ax xy (Spike.Stack.transV (weak yz) zb)).1
    have jy := (IntrinsicNamedAddition.restrict j (Spike.Stack.transV ax (weak xy)) yz zb).1
    have kx := (IntrinsicNamedAddition.restrict k ax xy (Spike.Stack.transV (weak yz) zb)).1
    have ky := (IntrinsicNamedAddition.restrict k (Spike.Stack.transV ax (weak xy)) yz zb).1
    have s₁ := PiecewiseMesh.supply.mpr ⟨jx.1,jy.1⟩
    have s₂ := PiecewiseMesh.supply.mpr ⟨PiecewiseMesh.supply.mpr ⟨kx.1,sp e⟩,
      PiecewiseMesh.supply.mpr ⟨ky.1,sp f⟩⟩
    have s₃ := PiecewiseMesh.supply.mpr ⟨PiecewiseMesh.supply.mpr ⟨kx.1,ky.1⟩,sp (add e f)⟩
    exact chain s₃ (chain s₂ (chain s₁ je.2 (pair_below l r))
      (regroup kx.1 ky.1 (MixedCriterion.law kx.2) (MixedCriterion.law ky.2)).1)
      (pair_below ke.1 (cp (add e f)))
  exact ⟨helper g h U V l.1 r.1,helper h g V U l.2 r.2⟩

def HasRate (G H : Graph) (M a b : Value) :=
  ∀ x y, le a x → lt x y → le y b → Budget (area x y M) (ordinary G x y) (ordinary H x y)

inductive Tiles (G H : Graph) (M : Value) : Value → Value → Prop
  | leaf {a b : Value} : lt a b → HasRate G H M a b → Tiles G H M a b
  | join {a b c : Value} : Tiles G H M a b → Tiles G H M b c → Tiles G H M a c

private theorem cp_fake (g : Integrates G a b) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Cauchy (ordinary G x y) :=
  MixedCriterion.law (IntrinsicNamedAddition.restrict g ax xy yb).1.2

theorem positive (h : Tiles G H M x y) : lt x y := by
  induction h with
  | leaf e _ => exact e
  | join _ _ p q => exact TubePatch.smaller p (weak q)

theorem rate (g : Integrates G a b) (h : Integrates H a b) (p : Tiles G H M x z)
    (ax : le a x) (zb : le z b) : HasRate G H M x z := by
  induction p with
  | leaf _ p => exact p
  | @join x y z L R l r =>
    intro u v xu uv vz
    by_cases uy : u.v*y.d<y.v*u.d
    · by_cases yv : y.v*v.d<v.v*y.d
      · have uy' : lt u y := uy
        have yv' : lt y v := yv
        have yz := Spike.Stack.transV (weak yv') vz
        have xy := Spike.Stack.transV xu (weak uy')
        have q := splice g h (Spike.Stack.transV ax xu) uy' yv' (Spike.Stack.transV vz zb)
          (l ax (Spike.Stack.transV yz zb) u y xu uy' (refl _))
          (r (Spike.Stack.transV ax xy) zb y v (refl _) yv' vz)
        have e := GaugeLedger.telescope u y v M
        have sg := (IntrinsicNamedAddition.restrict g (Spike.Stack.transV ax xu) uv (Spike.Stack.transV vz zb)).1.1
        have sh := (IntrinsicNamedAddition.restrict h (Spike.Stack.transV ax xu) uv (Spike.Stack.transV vz zb)).1.1
        exact ⟨chain (PiecewiseMesh.supply.mpr ⟨sh,sp _⟩) q.1
          (pair_below (cp_fake h (Spike.Stack.transV ax xu) uv (Spike.Stack.transV vz zb)) (recode e)),
          chain (PiecewiseMesh.supply.mpr ⟨sg,sp _⟩) q.2
          (pair_below (cp_fake g (Spike.Stack.transV ax xu) uv (Spike.Stack.transV vz zb)) (recode e))⟩
      · exact l ax (Spike.Stack.transV (weak (positive R)) zb) u v xu uv (order yv)
    · exact r (Spike.Stack.transV ax (weak (positive L))) zb u v (order uy) uv vz

#print axioms pair_below
#print axioms splice
#print axioms rate
end TiledRateBudget
