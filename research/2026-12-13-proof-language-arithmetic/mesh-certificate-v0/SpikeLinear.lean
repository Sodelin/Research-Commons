import SpikeJoint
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

-- Membership in the same open interval does not suffice: both values
-- must be supported at one and the same represented point.
def Common (F J : Data) (X Y : Point) :=
  ∀ p q, X.U p → lt p q → Y.L q → ∃ T : Point,
    T.L p ∧ T.U q ∧ (∃ Z, F T Z) ∧ ∃ W, J T W

theorem retag_joint {G : RationalDensity.Graph}
    (d : Common F J A B) (t : RealGrid.Partition G a b k X Y S)
    (left : ∀ p, X.U p → A.U p) (right : ∀ q, Y.L q → B.L q) :
    ∃ R, Mesh (superpose F J) k X Y R := by
  induction t with
  | @leaf X Y _ _ xy f _ _ =>
    obtain ⟨z,xz,yz⟩ := xy
    obtain ⟨p,pz,xp⟩ := X.core.right z xz
    obtain ⟨T,tp,tz,i⟩ := d p z (left _ xp) pz (right _ yz)
    obtain ⟨Z,e⟩ := common_tag.mpr i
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

theorem joint_supply :
    Supply (ordinary (superpose F J) X Y) ↔ less X Y ∧ Common F J X Y := by
  constructor
  · intro s
    obtain ⟨_,_,_,_,p,_⟩ := s 0
    refine ⟨ordered p,?_⟩
    intro u v xu uv yv
    obtain ⟨T,Z,l,r,h⟩ := Path.interior_tag s xu uv yv
    exact ⟨T,l,r,common_tag.mp ⟨Z,h⟩⟩
  rintro ⟨xy,d⟩ n
  obtain ⟨a,l⟩ := X.left
  obtain ⟨b,r⟩ := Y.right
  have e : RealWindow.Span a b X Y :=
    ⟨fun _ h => CutAudit.down X.core (weak h) l,xy,fun _ h => CutAudit.up Y.core (weak h) r⟩
  have h : RationalDensity.Dense (fun _ _ => True) a b :=
    fun x _ _ ax xb px xq => ⟨x,x,ax,xb,px,xq,True.intro⟩
  obtain ⟨_,p⟩ := RealWindow.every h e n
  obtain ⟨S,t⟩ := retag_joint d p (fun _ i => i) (fun _ i => i)
  obtain ⟨v,g⟩ := TubeDivision.possible (ready t) (positive n)
  exact ⟨v,n,Nat.le_refl _,S,t,g⟩

-- An arbitrary supplied sum reading is within its own output tolerance
-- of a pair of legitimate individual readings at exactly the same stage.
theorem split_read (h : ordinary (superpose F J) X Y n v) :
    ∃ x y, ordinary F X Y n x ∧ ordinary J X Y n y ∧ Near (stage n) v (add x y) := by
  obtain ⟨S,p,i,a⟩ := h
  obtain ⟨L,R,l,r,t⟩ := unzip p
  obtain ⟨j,f⟩ := center (ready l).2 (positive n)
  obtain ⟨o,g⟩ := center (ready r).2 (positive n)
  obtain ⟨x,y,z,h₁,h₂,h₃,e⟩ := t ((j+o)+i)
  obtain ⟨d,c⟩ := a z (lower_cutoff (Nat.le_add_left _ _) h₃)
  exact ⟨x,y,⟨L,l,f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) h₁)⟩,
    ⟨R,r,g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) h₂)⟩,
    fun b => d (carrySep rfl e.symm b),fun b => c (carrySep e.symm rfl b)⟩

theorem sum_cauchy (f : Cauchy (ordinary F X Y)) (g : Cauchy (ordinary J X Y)) :
    Cauchy (ordinary (superpose F J) X Y) := by
  intro k hk
  have v := mulPos (positive 1) hk
  have w := mulPos (positive 1) v
  obtain ⟨m,e⟩ := oneRep w
  obtain ⟨n,h⟩ := PiecewiseMesh.close f g _ w
  refine ⟨m+n,?_⟩
  rintro x y ⟨i,pi,u⟩ ⟨j,pj,t⟩ bad
  obtain ⟨p,q,b,c,r⟩ := split_read u
  obtain ⟨s,z,d,a,l⟩ := split_read t
  have left : 2*(2*k) ≤ stage i := e.symm ▸ TubeFTC.stageLe (Nat.le_trans (Nat.le_add_right _ _) pi)
  have right : 2*(2*k) ≤ stage j := e.symm ▸ TubeFTC.stageLe (Nat.le_trans (Nat.le_add_right _ _) pj)
  have hi := Nat.le_trans (Nat.le_add_left _ _) pi
  have hj := Nat.le_trans (Nat.le_add_left _ _) pj
  have near : Near (2*(2*k)) (add p q) (add s z) :=
    ⟨h _ _ (assemble ⟨j,hj,d⟩ ⟨j,hj,a⟩) (assemble ⟨i,hi,b⟩ ⟨i,hi,c⟩),
     h _ _ (assemble ⟨i,hi,b⟩ ⟨i,hi,c⟩) (assemble ⟨j,hj,d⟩ ⟨j,hj,a⟩)⟩
  have zz := rightScale v (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at zz
  have t' := RationalProgram.clip v (tri zz right) l
  exact (chain (chain (RationalProgram.clip w left r) near) ⟨t'.2,t'.1⟩).2 bad

theorem sharp (f : Cauchy (ordinary F X Y)) (g : Cauchy (ordinary J X Y)) :
    Ready (ordinary (superpose F J) X Y) ↔ less X Y ∧ Common F J X Y :=
  ⟨fun h => joint_supply.mp h.1,fun h => ⟨joint_supply.mpr h,sum_cauchy f g⟩⟩

theorem linear (f : Cauchy (ordinary F X Y)) (g : Cauchy (ordinary J X Y))
    (xy : less X Y) (d : Common F J X Y) :
    Ready (ordinary F X Y) ∧ Ready (ordinary J X Y) ∧ Ready (ordinary (superpose F J) X Y) ∧
    PlusCuts (ordinary F X Y) (ordinary J X Y) (ordinary (superpose F J) X Y) := by
  have h := (sharp f g).mpr ⟨xy,d⟩
  obtain ⟨l,r,_,p⟩ := PureSeam.exact_cuts (joint h.1) f g h.2
  exact ⟨⟨l,f⟩,⟨r,g⟩,h,p⟩

#print axioms retag_joint
#print axioms joint_supply
#print axioms split_read
#print axioms sum_cauchy
#print axioms sharp
#print axioms linear
end Spike.Stack
