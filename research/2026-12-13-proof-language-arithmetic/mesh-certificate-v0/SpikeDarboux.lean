import SpikeCross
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


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

-- At any *independent* positive precisions, one can enclose the
-- score from below and above with tube centres bearing strict tests.
theorem straddle (c : Ready L) (hk : 0<k) :
    ∃ p q, Lower L p ∧ Upper L q ∧ Tube k L p ∧ Tube k L q := by
  obtain ⟨_,p,q,l,r,d,_⟩ := ClosureTag.exists_estimate (CutHost.value (CleanCut.cut c.1 c.2)) hk
  refine ⟨p,q,l,r,?_⟩
  change Lower L p at l
  change Upper L q at r
  obtain ⟨i,hi,m,h⟩ := l
  obtain ⟨j,hj,n,g⟩ := r
  have b (v : Value) (f : Late L (m+n) v) : le p v ∧ le v q :=
    ⟨weak (RelationalTail.pos hi (h v (lower_cutoff (Nat.le_add_right _ _) f))),
     weak (RelationalTail.pos hj (g v (lower_cutoff (Nat.le_add_left _ _) f)))⟩
  exact ⟨⟨m+n,fun v f => ⟨fun e => d (CutMesh.right hk (b v f).2 e),
    fun e => noLt (b v f).1 (RelationalTail.pos hk e)⟩⟩,
    ⟨m+n,fun v f => ⟨fun e => noLt (b v f).2 (RelationalTail.pos hk e),
    fun e => d (CutMesh.left hk (b v f).1 e)⟩⟩⟩

theorem Dom.centres (d : Dom L R) (hi : 0<i) (hj : 0<j) :
    ∃ p q, Tube i L p ∧ Tube j R q ∧ lt p q := by
  obtain ⟨p,_,a,_,t,_⟩ := straddle d.lo hi
  obtain ⟨_,q,_,b,_,u⟩ := straddle d.hi hj
  exact ⟨p,q,t,u,(CleanCut.cut d.hi.1 d.hi.2).separated _ _
    (RelationalTail.lower_transfer d.lo.1 d.bound a) b⟩

-- Single-scale, single-partition test. The third score merely records
-- the compatibility of two independently tagged copies of the same cells.
def Spread (F : Data) (X Y : Point) (k : Int) (n : Nat) :=
  ∀ L R S x y, Link F F (stage n) X Y L R S →
    Tube (stage n) L x → Tube (stage n) R y → ¬Sep k x y

def Mixed (F : Data) (X Y : Point) (k : Int) (n : Nat) :=
  ∀ x y, Late (ordinary F X Y) n x → Late (ordinary F X Y) n y → ¬Sep k y x

theorem Mixed.test (h : Mixed F X Y k n) : Spread F X Y k n := by
  intro L R S x y p t u
  obtain ⟨l,r,_⟩ := unzip p
  exact h y x ⟨n,Nat.le_refl _,R,r,u⟩ ⟨n,Nat.le_refl _,L,l,t⟩

theorem at_stage (v : Late (ordinary F X Y) n x) :
    ∃ L, Mesh F (stage n) X Y L ∧ Tube (stage n) L x := by
  obtain ⟨m,e,L,t,j,f⟩ := v
  have d := TubeFTC.stageLe e
  exact ⟨L,Path.weaken t (positive n) d,j,
    fun _ z => RationalProgram.clip (positive n) d (f _ z)⟩

-- The same n works for *all* finer stages, even across unrelated trees.
-- The 2k in the premise pays for one retag per tree; no third error.
theorem Spread.mixed (s : Rich F X Y) (hk : 0<k)
    (h : Spread F X Y (2*k) n) : Mixed F X Y k n := by
  intro y x u v gap
  obtain ⟨L,l,t⟩ := at_stage u
  obtain ⟨R,r,w⟩ := at_stage v
  apply cross_menu (menu (J:=F) l) (menu (J:=F) r) s
  rintro ⟨U,V,⟨S,g⟩,⟨W,f⟩,d⟩
  obtain ⟨p,q,a,b,ltpq⟩ := d.centres (positive n) (positive n)
  have e := (RelationalTail.split gap p).resolve_right (h _ _ _ _ _ (swap g) a t)
  exact h _ _ _ _ _ f w b (CutMesh.right (mulPos (positive 1) hk) (weak ltpq) e)

def Darboux (F : Data) (X Y : Point) :=
  ∀ k : Int, 0<k → ∃ n, Spread F X Y k n

theorem test_iff (s : Rich F X Y) : Darboux F X Y ↔ Cauchy (ordinary F X Y) := by
  constructor
  · intro h k hk
    obtain ⟨n,g⟩ := h _ (mulPos (positive 1) hk)
    exact ⟨n,g.mixed s hk⟩
  intro c k hk
  obtain ⟨n,g⟩ := c k hk
  exact ⟨n,Mixed.test g⟩

theorem criterion :
    Ready (ordinary F X Y) ↔ Supply (ordinary F X Y) ∧ Darboux F X Y := by
  have r (s : Supply (ordinary F X Y)) : Rich F X Y := fun _ _ p t q =>
    Path.interior_tag s p t q
  exact ⟨fun c => ⟨c.1,(test_iff (r c.1)).mpr c.2⟩,
         fun c => ⟨c.1,(test_iff (r c.1)).mp c.2⟩⟩

#print axioms straddle
#print axioms Dom.centres
#print axioms Mixed.test
#print axioms at_stage
#print axioms Spread.mixed
#print axioms test_iff
#print axioms criterion
end Twin
end Spike.Stack
