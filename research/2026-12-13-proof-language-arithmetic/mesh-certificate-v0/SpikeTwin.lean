import SpikeGap
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)

-- Every leaf has one physical interval and one certified width.
-- The input tags are independent. Only the ordinate sum is weighted
-- in the third score; no global pointwise sum graph is used.
inductive Link (F J : Data) (k : Int) :
    Point → Point → Family → Family → Family → Prop where
  | leaf {X Y T A B E Z : Point} :
      less X Y → Fine k X Y → Tagged X T Y → F T A → Tagged X Z Y → J Z B →
      Adds A B E → Link F J k X Y (score X Y A) (score X Y B) (score X Y E)
  | join {X Y Z : Point} {L R S U V W : Family} :
      Link F J k X Y L R S → Link F J k Y Z U V W →
      Link F J k X Z (pair L U) (pair R V) (pair S W)

def read (F J : Data) (X Y : Point) : Family :=
  fun n v => ∃ L R S, Link F J (stage n) X Y L R S ∧ Tube (stage n) S v

theorem unzip (h : Link F J k X Y L R S) :
    Mesh F k X Y L ∧ Mesh J k X Y R ∧ Ready S ∧ Tied L R S := by
  induction h with
  | @leaf X Y T A B E Z o d f g i j u =>
    exact ⟨.leaf o d f g,.leaf o d i j,RealGrid.weight _ _ _,leaf_joint u X Y⟩
  | join _ _ l r =>
    obtain ⟨p,q,c,a⟩ := l
    obtain ⟨u,v,d,b⟩ := r
    refine ⟨.join p u,.join q v,⟨PiecewiseMesh.supply.mpr ⟨c.1,d.1⟩,
      PiecewiseMesh.close c.2 d.2⟩,?_⟩
    intro n
    obtain ⟨x,y,z,l,r,f,h⟩ := a n
    obtain ⟨x',y',z',l',r',f',h'⟩ := b n
    refine ⟨_,_,_,assemble l l',assemble r r',assemble f f',?_⟩
    rw [exchange]
    exact carryAdd h h'

theorem swap (h : Link F J k X Y L R S) : Link J F k X Y R L S := by
  induction h with
  | @leaf X Y T A B E Z o d f g i j u =>
    have c := PiecewiseMesh.close (RealGrid.ready B).2 (RealGrid.ready A).2
    have e := PiecewiseMesh.close (RealGrid.ready A).2 (RealGrid.ready B).2
    have w := PiecewiseMesh.supply.mpr (And.intro (RealGrid.supply B) (RealGrid.supply A))
    have t := PiecewiseMesh.supply.mpr (And.intro (RealGrid.supply A) (RealGrid.supply B))
    refine .leaf o d i j f g ?_
    have a : Agree (pair (guess B) (guess A)) (pair (guess A) (guess B)) := by
      apply (RelationalTail.same_iff w t c e).mpr
      apply JoinAudit.exact_enough w t c e
      intro n
      obtain ⟨x,l⟩ := RealGrid.supply A n
      obtain ⟨y,r⟩ := RealGrid.supply B n
      exact ⟨_,_,assemble r l,assemble l r,by rw [symV]⟩
    intro p
    exact ⟨((FixedSorted.both w t a p).1).trans (u p).1,
           ((FixedSorted.both w t a p).2).trans (u p).2⟩
  | join _ _ l r => exact .join l r

-- Preserve a supplied left mesh literally, including its arbitrary tags
-- and all raw score choices, and find right tags on exactly its cells.
theorem align (s : Supply (ordinary J A B)) (h : Mesh F k X Y L)
    (left : ∀ p, X.U p → A.U p) (right : ∀ q, Y.L q → B.L q) :
    ∃ R S, Link F J k X Y L R S := by
  induction h with
  | @leaf X Y T Z xy d f g =>
    obtain ⟨z,xz,yz⟩ := xy
    obtain ⟨p,pz,xp⟩ := X.core.right z xz
    obtain ⟨V,W,tp,tz,i⟩ := Path.interior_tag s (left _ xp) pz (right _ yz)
    obtain ⟨E,e⟩ := adds Z W
    exact ⟨_,_,.leaf (T:=T) (Z:=V) ⟨z,xz,yz⟩ d f g
      ⟨fun _ l => CutAudit.down V.core (weak (CutAudit.separated X.core l xp)) tp,
       fun _ u => CutAudit.up V.core (weak (CutAudit.separated Y.core yz u)) tz⟩ i e⟩
  | @join X Y Z _ _ l r f g =>
    obtain ⟨p,xp,yp⟩ := ordered l
    obtain ⟨q,yq,zq⟩ := ordered r
    obtain ⟨_,_,L⟩ := f left (fun _ u =>
      right _ (CutAudit.down Z.core (weak (CutAudit.separated Y.core u yq)) zq))
    obtain ⟨_,_,R⟩ := g (fun _ v =>
      left _ (CutAudit.up X.core (weak (CutAudit.separated Y.core yp v)) xp)) right
    exact ⟨_,_,.join L R⟩

theorem same_site (h : Mesh (superpose F J) k X Y S) : ∃ L R, Link F J k X Y L R S := by
  induction h with
  | leaf o d t g =>
    obtain ⟨_,_,f,j,e⟩ := g
    exact ⟨_,_,.leaf o d t f t j e⟩
  | join _ _ l r =>
    obtain ⟨_,_,u⟩ := l
    obtain ⟨_,_,v⟩ := r
    exact ⟨_,_,.join u v⟩

#print axioms unzip
#print axioms swap
#print axioms align
#print axioms same_site
end Twin
end Spike.Stack
