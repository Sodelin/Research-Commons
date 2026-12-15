import SquareTaggedTransport
set_option autoImplicit false
namespace SquareTagIntegration
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open AdjacentSplice (Sat)
open SquareTaggedTransport (sq LocalError)
open RationalSquareObstruction (squarePulled)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open LengthWeightedGrid (inverse_rank required required_pos)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Late Cauchy Sep lower_cutoff)
open NamedGraph (Agree)
open MovingWindow (atom Near)
open EndpointMotion (add)
open MixedMesh (stage)
variable {G : Graph} {a b x y : Value}

def CofinalError (G : Graph) :=
  ∀ (m : Int) (hm : 0<m), ∃ k : Int, 0<k ∧ LocalError (Sat G) k (inverse_rank m hm)

private theorem stage_le {i n : Nat} (p : i≤n) : stage i≤stage n := by
  have t : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

private theorem enlarge {j k : Int} {M : Value} (hj : 0<j) (hk : j≤k)
    (l : LocalError (Sat G) j M) : LocalError (Sat G) k M := by
  intro x y t u w a b xy fine xt ty g e
  have z : Near k x y := ⟨fine,fun bad=>noLt (weak xy) (RelationalTail.pos (tri hj hk) bad)⟩
  exact l x y t u w a b xy (FiniteModulusSum.monotone hj hk z).1 xt ty g e

private theorem move_sep {j : Int} {x e : Value} (s : Sep j x (add x e)) : Sep j (atom 0) e := by
  rw [Spike.Stack.symV x e] at s
  rw [←Spike.Stack.ze x] at s
  exact (FamilyFTC.shiftSep _ _ _ _).mp (by
    rw [Spike.Stack.ze]; exact s)

def ApproxMatch (F H : Family) :=
  ∀ n j, 0<j → ∃ m,∀ v,Late F m v→∃ w,Late H n w ∧ Near j v w

theorem agree_match {F H : Family} (c : Cauchy H) (h : ApproxMatch F H) : Agree F H := by
  constructor
  · intro j hj
    have p := mulPos (positive 1) hj
    obtain ⟨n,g⟩ := c _ p
    obtain ⟨m,f⟩ := h n _ p
    refine ⟨n+m,?_⟩
    intro v w hv hw bad
    obtain ⟨u,hu,e⟩ := f v (lower_cutoff (Nat.le_add_left _ _) hv)
    have hz := lower_cutoff (Nat.le_add_right n m) hw
    exact (TubeAtlas.near_join e (show Near (2*j) u w from ⟨g w u hz hu,g u w hu hz⟩)).2 bad
  · intro j hj
    have p := mulPos (positive 1) hj
    obtain ⟨n,g⟩ := c _ p
    obtain ⟨m,f⟩ := h n _ p
    refine ⟨n+m,?_⟩
    intro v w hv hw bad
    obtain ⟨u,hu,e⟩ := f w (lower_cutoff (Nat.le_add_left _ _) hw)
    have hz := lower_cutoff (Nat.le_add_right n m) hv
    exact (TubeAtlas.near_join e (show Near (2*j) u v from ⟨g v u hz hu,g u v hu hz⟩)).1 bad

theorem matching (l : CofinalError G) (ax : le (atom 1) a) (yb : le b (atom 2))
    (ab : lt a b) :
    ApproxMatch (ordinary (squarePulled G) a b) (ordinary G (sq a) (sq b)) := by
  intro n j hj
  let m := required a b j
  let hm := required_pos ab hj
  obtain ⟨k,hk,e⟩ := l m hm
  have w : 0<4*stage n := mulPos (by decide : (0:Int)<4) (positive n)
  obtain ⟨i,hi⟩ := oneRep (mulPos (positive 1) hk)
  obtain ⟨q,hq⟩ := oneRep w
  change 2*k=stage i at hi
  change 4*stage n=stage q at hq
  refine ⟨i+q,?_⟩
  rintro v ⟨p,lp,src⟩
  have ki : k≤stage i := by
    rw [←hi,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
    exact (FiniteModulusSum.int_sum _ _ hk hk).1
  have kip := tri ki (stage_le (Nat.le_trans (Nat.le_add_right i q) lp))
  have qip : 4*stage n≤stage p := hq.symm ▸ stage_le (Nat.le_trans (Nat.le_add_left q i) lp)
  obtain ⟨w,t,L,R⟩ := SquareTaggedTransport.map_actual (positive n) qip (enlarge hk kip e) src ax yb
  have small := LengthWeightedGrid.whole_small ab hj
  exact ⟨w,⟨n,Nat.le_refl _,t⟩,fun B=>small (move_sep (CutMesh.right hj R B)),
    fun B=>small (move_sep (CutMesh.right hj L B))⟩

theorem recover (l : CofinalError G) (d : Dense (squarePulled G) (atom 1) (atom 2))
    (g : Integrates G (atom 1) (atom 4)) :
    Integrates (squarePulled G) (atom 1) (atom 2) ∧
      Agree (ordinary (squarePulled G) (atom 1) (atom 2)) (ordinary G (atom 1) (atom 4)) := by
  have h := SquareTaggedTransport.source_supply d
  have p : ApproxMatch (ordinary (squarePulled G) (atom 1) (atom 2)) (ordinary G (atom 1) (atom 4)) :=
    matching l (refl _) (refl _) (by change (1:Int)<2; decide)
  have e := agree_match (MixedCriterion.law g.2) p
  exact ⟨⟨h,CleanCut.cut h (NamedGraph.trans g.1 e ⟨e.2,e.1⟩).1⟩,e⟩

#print axioms agree_match
#print axioms matching
#print axioms recover
end SquareTagIntegration
