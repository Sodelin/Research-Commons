import MonotoneMeshBudget
set_option autoImplicit false
namespace CofinalMeshBudget
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le area)
open CutAudit (lt)
open AdjacentSplice (Sat)
open EndpointMotion (add)
open RelationalTail (Sep Late Supply)
open MovingWindow (Near)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV both exchange)
open LengthWeightedGrid (inverse_rank required required_pos)
open MixedMesh (stage)
variable {a b x y v M : Value} {G H : Graph} {f : Value→Value} {j k i D : Int}
open MonotoneMeshBudget (Local Cofinal)

def Monotone (f : Value→Value) (a b : Value) :=
  (∀ x y,le a x → le x y → le y b → le (f x) (f y)) ∧
  (∀ x y,le a x → lt x y → le y b → lt (f x) (f y))

def GuardAt (f : Value→Value) (a b : Value) (j i : Int) :=
  ∀ x y,le a x → lt x y → le y b → Sep j (f x) (f y) → Sep i x y

/-- Each requested finite target rank admits some finite source rank.
    No single bound, algorithm selecting a rank, or uniform factor is required. -/
def Geometry (f : Value→Value) (a b : Value) :=
  Monotone f a b ∧ ∀ j,0<j → ∃ i,0<i ∧ GuardAt f a b j i

theorem fixed (g : MonotoneMeshBudget.Geometry f a b D) : Geometry f a b :=
  ⟨⟨g.2.1,g.2.2.1⟩,fun j hj=>⟨D*j,mulPos g.1 hj,fun x y=>g.2.2.2 j x y hj⟩⟩

theorem mesh (g : Monotone f a b) (guard : GuardAt f a b j i) (hi : 0<i) (ik : i≤k)
    (e : Local f H G a b k M) (p : Sum H k x y v) (a' : le a x) (b' : le y b) :
    ∃ w,Sum (Sat G) j (f x) (f y) w ∧ le v (add w (area x y M)) ∧ le w (add v (area x y M)) := by
  have hk := tri hi ik
  induction p with
  | @leaf x y t v xy fine xt ty h =>
    obtain ⟨u,q,l,r⟩ := e x y t v a' b' xy fine xt ty h
    have tb := transV ty b'
    have at' := transV a' xt
    have c : Near k x y := ⟨fine,fun e=>noLt (weak xy) (RelationalTail.pos hk e)⟩
    have near := (FiniteModulusSum.monotone hi ik c).1
    exact ⟨_,.leaf (g.2 x y a' xy b') (fun h=>near (guard x y a' xy b' h))
      (g.1 x t a' xt tb) (g.1 t y at' ty b') q,l,r⟩
  | join p q L R =>
    obtain ⟨u,l,al,bl⟩ := L a' (transV (weak (OrdinaryTag.positive_span q)) b')
    obtain ⟨w,r,ar,br⟩ := R (transV a' (weak (OrdinaryTag.positive_span p))) b'
    have a := both al ar
    have b := both bl br
    rw [exchange] at a b
    exact ⟨_,.join l r,
      GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) a,
      GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) b⟩

theorem actual (g : Monotone f a b) (guard : GuardAt f a b j i) (hi : 0<i) (ik : i≤k)
    (e : Local f H G a b k M) (p : Sum H k x y v) (a' : le a x) (b' : le y b) :
    ∃ w,Sum G j (f x) (f y) w ∧ le v (add w (area x y M)) ∧ le w (add v (area x y M)) := by
  obtain ⟨u,p,c,d⟩ := mesh g guard hi ik e p a' b'
  obtain ⟨w,q,e⟩ := AffineSaturatedTransport.strip p
  exact ⟨w,q,GaugeReplay.carryLe rfl (GaugeReplay.carryAdd e rfl) c,GaugeReplay.carryLe e rfl d⟩

private theorem promote {i k : Int} (hi : 0<i) (ik : i≤k)
    (l : Local f H G a b i M) : Local f H G a b k M := by
  intro x y t v a b xy fine xt ty g
  have z : Near k x y := ⟨fine,fun bad=>noLt (weak xy) (RelationalTail.pos (tri hi ik) bad)⟩
  exact l x y t v a b xy (FiniteModulusSum.monotone hi ik z).1 xt ty g

private theorem stage_le {i n : Nat} (p : i≤n) : stage i≤stage n := by
  have t : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

private theorem move_sep {j : Int} {x e : Value} (s : Sep j x (add x e)) : Sep j (MovingWindow.atom 0) e := by
  rw [Spike.Stack.symV x e] at s
  rw [←Spike.Stack.ze x] at s
  exact (FamilyFTC.shiftSep _ _ _ _).mp (by rw [Spike.Stack.ze]; exact s)

theorem matching (geom : Geometry f a b) (l : Cofinal f H G a b) (ab : lt a b) :
    SquareTagIntegration.ApproxMatch (ordinary H a b) (ordinary G (f a) (f b)) := by
  intro n j hj
  let m := required a b j
  let hm := required_pos ab hj
  obtain ⟨k,hk,e⟩ := l m hm
  obtain ⟨t,w,guard⟩ := geom.2 (stage n) (positive n)
  obtain ⟨i,hi⟩ := oneRep hk
  obtain ⟨q,hq⟩ := oneRep w
  change k=stage i at hi
  change t=stage q at hq
  refine ⟨i+q,?_⟩
  rintro v ⟨p,lp,src⟩
  have kip : k≤stage p := hi.symm ▸ stage_le (Nat.le_trans (Nat.le_add_right i q) lp)
  have qip : t≤stage p := hq.symm ▸ stage_le (Nat.le_trans (Nat.le_add_left q i) lp)
  obtain ⟨w,t,L,R⟩ := actual geom.1 guard w qip (promote hk kip e) src (refl _) (refl _)
  have small := LengthWeightedGrid.whole_small ab hj
  exact ⟨w,⟨n,Nat.le_refl _,t⟩,fun B=>small (move_sep (CutMesh.right hj R B)),
    fun B=>small (move_sep (CutMesh.right hj L B))⟩

theorem recover (geom : Geometry f a b) (l : Cofinal f H G a b) (ab : lt a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b)) :
    Integrates H a b ∧ Agree (ordinary H a b) (ordinary G (f a) (f b)) := by
  have e := SquareTagIntegration.agree_match (MixedCriterion.law g.2) (matching geom l ab)
  exact ⟨⟨s,CleanCut.cut s (NamedGraph.trans g.1 e ⟨e.2,e.1⟩).1⟩,e⟩

#print axioms mesh
#print axioms actual
#print axioms matching
#print axioms recover
#print axioms fixed
end CofinalMeshBudget
