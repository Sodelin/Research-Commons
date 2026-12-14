import SpikeConcord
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

-- Literal cofinal rational witnesses of completed addition come
-- from the inside-bracket definition of guess.
theorem ordinate (e : Adds X Y Z) : Exact (guess X) (guess Y) (guess Z) := by
  intro n
  obtain ⟨_,a,b,l,r,d,_⟩ := ClosureTag.exists_estimate Z (positive n)
  obtain ⟨i,hi,p,f⟩ := (e a).1.mpr l
  obtain ⟨j,hj,q,g⟩ := (e b).2.mpr r
  obtain ⟨x,u⟩ := RealGrid.supply X (n+(p+q))
  obtain ⟨y,v⟩ := RealGrid.supply Y (n+(p+q))
  have t := lower_cutoff (Nat.le_add_left _ _) (assemble u v)
  exact ⟨x,y,lower_cutoff (Nat.le_add_right _ _) u,lower_cutoff (Nat.le_add_right _ _) v,
    n,Nat.le_refl _,a,b,l,r,d,
    weak (RelationalTail.pos hi (f _ (lower_cutoff (Nat.le_add_right _ _) t))),
    weak (RelationalTail.pos hj (g _ (lower_cutoff (Nat.le_add_left _ _) t)))⟩

def Tied (L R S : Family) := ∀ n, ∃ x y z,
  Late L n x ∧ Late R n y ∧ Late S n z ∧ Same z (add x y)

theorem leaf_joint (e : Adds A B E) (X Y : Point) :
    Tied (RealGrid.score X Y A) (RealGrid.score X Y B) (RealGrid.score X Y E) := by
  intro n
  obtain ⟨x,u⟩ := RealGrid.supply X n
  obtain ⟨y,v⟩ := RealGrid.supply Y n
  obtain ⟨a,b,f,g,h⟩ := ordinate e n
  exact ⟨area x y a,area x y b,area x y (add a b),
    ⟨n,Nat.le_refl _,x,y,a,u,v,f,rfl⟩,⟨n,Nat.le_refl _,x,y,b,u,v,g,rfl⟩,
    ⟨n,Nat.le_refl _,x,y,_,u,v,h,rfl⟩,GaugeLedger.linear _ _ _ _⟩

-- No compatibility between input ordinates beyond the actual shared
-- tag and membership in the two relations is used.
theorem unzip (p : Mesh (superpose F J) k X Y S) :
    ∃ L R, Mesh F k X Y L ∧ Mesh J k X Y R ∧ Tied L R S := by
  induction p with
  | @leaf X Y T Z o h t g =>
    obtain ⟨A,B,f,j,e⟩ := g
    exact ⟨_,_,.leaf o h t f,.leaf o h t j,leaf_joint e X Y⟩
  | join _ _ l r =>
    obtain ⟨_,_,p,q,a⟩ := l
    obtain ⟨_,_,u,v,b⟩ := r
    refine ⟨_,_,.join p u,.join q v,?_⟩
    intro n
    obtain ⟨x,y,z,l,r,f,h⟩ := a n
    obtain ⟨x',y',z',l',r',f',h'⟩ := b n
    refine ⟨_,_,_,assemble l l',assemble r r',assemble f f',?_⟩
    rw [exchange]
    exact carryAdd h h'

theorem center (f : Cauchy L) (hk : 0<k) : ∃ i, ∀ x, Late L i x → Tube k L x := by
  obtain ⟨i,g⟩ := f _ hk
  exact ⟨i,fun x h => ⟨i,fun y e => ⟨g y x e h,g x y h e⟩⟩⟩

theorem retube (e : Same y x) (f : Tube k L y) : Tube k L x := by
  obtain ⟨i,t⟩ := f
  exact ⟨i,fun z a => ⟨fun h => (t z a).1 (carrySep e.symm rfl h),
    fun h => (t z a).2 (carrySep rfl e.symm h)⟩⟩

theorem joint (s : Supply (ordinary (superpose F J) X Y)) :
    Exact (ordinary F X Y) (ordinary J X Y) (ordinary (superpose F J) X Y) := by
  intro n
  obtain ⟨_,m,nm,S,h,_⟩ := s n
  obtain ⟨L,R,p,q,t⟩ := unzip h
  obtain ⟨i,f⟩ := center (ready p).2 (positive m)
  obtain ⟨j,g⟩ := center (ready q).2 (positive m)
  obtain ⟨o,a⟩ := center (ready h).2 (positive m)
  obtain ⟨x,y,z,l,r,v,e⟩ := t ((i+j)+o)
  exact ⟨x,y,⟨m,nm,L,p,f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) l)⟩,
    ⟨m,nm,R,q,g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) r)⟩,
    m,nm,S,h,retube e (a _ (lower_cutoff (Nat.le_add_left _ _) v))⟩

#print axioms ordinate
#print axioms leaf_joint
#print axioms unzip
#print axioms center
#print axioms retube
#print axioms joint
end Spike.Stack
