import ReverseCellSupport1740
import EmptyGraphRetagging1735
set_option autoImplicit false
namespace UniformTagReplacement
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open RationalDensity (Graph Dense)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open AdjacentSplice (Sat)
open MovingWindow (Near)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open NamedGraph (Agree)
open EndpointMotion (add)
open LengthWeightedGrid (inverse_rank)
open EmptyGraphRetagging (idChart)
open ArbitraryTag (Lip)
variable {a b : Value} {A B E : Graph}

def In (a b x : Value) := le a x ∧ le x b

def CrossMod (A B : Graph) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ k : Int,0<k ∧
    ∀ x y u v, In a b x → In a b y → A x u → B y v → Near k x y → Near j u v

private theorem area_mono {x y l u : Value} (xy : lt x y) (lu : le l u) :
    le (area x y l) (area x y u) := by
  have f := scale ((gap _ _).mp xy) lu
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area] at q ⊢
  simp only [slide,timesComm,switch] at q ⊢
  exact q

private theorem error {j : Int} {l u : Value} (p : 0<j) (g : ¬Sep j l u) :
    le u (add l (inverse_rank j p)) := by
  have h := order (fun e => g (weak e))
  unfold le
  dsimp only [add,AdjacentSplice.plus,inverse_rank]
  rw [timesSub] at h
  have e := orderJoin h (refl (j*(l.v*u.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at e
  rw [distributeLeft,Int.one_mul]
  simp only [slide,timesComm,switch] at e ⊢
  rw [comm]
  exact e

theorem common_lip {M : Int} (F : Lip E M)
    (S : ∀ x u,A x u → E x u) (T : ∀ x u,B x u → E x u) :
    CrossMod A B a b := by
  intro j hj
  refine ⟨NamedGraph.request j M,NamedGraph.request_pos j M,?_⟩
  intro x y u v _ _ J K C
  constructor
  · intro bad
    exact (NamedGraph.reflect F hj (T _ _ K) (S _ _ J) bad).elim C.1 C.2
  · intro bad
    exact (NamedGraph.reflect F hj (S _ _ J) (T _ _ K) bad).elim C.2 C.1

theorem cofinal (C : CrossMod A B a b) (H : ReverseCellSupport.Cells B a b) :
    FlexibleMeshBudget.Cofinal idChart A B a b := by
  intro m hm
  obtain ⟨k,hk,F⟩ := C m hm
  refine ⟨k,hk,?_⟩
  intro x y t u ax yb xy fine xt ty J
  obtain ⟨z,v,xz,zy,K⟩ := H x y ax xy yb
  have N : Near k t z := ⟨
    fun e=>fine (CutMesh.left hk xt (CutMesh.right hk (weak zy) e)),
    fun e=>fine (CutMesh.left hk (weak xz) (CutMesh.right hk ty e))⟩
  have W := F t z u v ⟨transV ax xt,transV ty yb⟩
    ⟨transV ax (weak xz),transV (weak zy) yb⟩ J K N
  exact ⟨z,v,weak xz,weak zy,⟨z,v,K,rfl,rfl⟩,
     GaugeReplay.carryLe rfl (GaugeLedger.linear x y v _) (area_mono xy (error hm W.2)),
     GaugeReplay.carryLe rfl (GaugeLedger.linear x y u _) (area_mono xy (error hm W.1))⟩

theorem exact (ab : lt a b) (C : CrossMod A B a b) (D : Dense A a b) (T : Integrates B a b) :
    Integrates A a b ∧ Agree (ordinary A a b) (ordinary B a b) := by
  have DB := (OrdinaryTag.supply.mp T.1).2
  have H := (ReverseCellSupport.dense_iff ab).mpr DB
  exact FlexibleMeshBudget.recover (EmptyGraphRetagging.geometry a b) (cofinal C H) ab
    (OrdinaryTag.supply.mpr ⟨ab,D⟩) T

theorem reverse (C : CrossMod A B a b) : CrossMod B A a b := by
  intro j hj
  obtain ⟨k,hk,S⟩ := C j hj
  refine ⟨k,hk,?_⟩
  intro x y u v P Q J K N
  have W := S y x v u Q P K J ⟨N.2,N.1⟩
  exact ⟨W.2,W.1⟩

theorem integrability_iff (ab : lt a b) (C : CrossMod A B a b)
    (D : Dense A a b) (F : Dense B a b) :
    Integrates A a b ↔ Integrates B a b :=
  ⟨fun T=>(exact ab (reverse C) F T).1,fun T=>(exact ab C D T).1⟩

open ClosureTag (Inside)
open CutHost (Point)
open IntrinsicDirectedAnchor (intrinsic)

theorem intrinsic_exact (ab : lt a b) (C : CrossMod A B a b) (D : Dense A a b)
    (T : Integrates B a b) {X Y : Point} (X' : Inside a b X) (Y' : Inside a b Y) :
    Agree (intrinsic A X' Y') (intrinsic B X' Y') := by
  have W := (exact ab C D T).1
  apply IntrinsicWindowTransport.same_window W T _ X' Y'
  intro x y ax xy yb
  have L := (IntrinsicNamedAddition.restrict W ax xy yb).1
  have R := (IntrinsicNamedAddition.restrict T ax xy yb).1
  have C' : CrossMod A B x y := by
    intro j hj
    obtain ⟨k,hk,S⟩ := C j hj
    exact ⟨k,hk,fun p q u v E F=>S p q u v
      ⟨transV ax E.1,transV E.2 yb⟩ ⟨transV ax F.1,transV F.2 yb⟩⟩
  exact (exact xy C' (OrdinaryTag.supply.mp L.1).2 R).2

#print axioms common_lip
#print axioms cofinal
#print axioms exact
#print axioms intrinsic_exact
#print axioms reverse
#print axioms integrability_iff
end UniformTagReplacement
