import SpikeDom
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

-- A context is the exact menu of possible second-score readouts
-- for a fixed first tree. Allows recoded seams with identical cuts.
inductive Menu (J : Data) : Point → Point → (Family → Prop) → Prop where
  | leaf {X Y P} : less X Y →
      (∀ T Z, Tagged X T Y → J T Z → ∃ R, P R ∧ Dom R (score X Y Z) ∧ Dom (score X Y Z) R) →
      Menu J X Y P
  | join {X M Y P Q H} : Menu J X M P → Menu J M Y Q →
      (∀ L R, P L → Q R → Ready L → Ready R → H (pair L R)) → Menu J X Y H

theorem Menu.ordered (m : Menu J X Y P) : less X Y := by
  induction m with
  | leaf h _ => exact h
  | join _ _ _ l r => exact CutHost.trans l r

theorem menu (m : Mesh F k X Y L) :
    Menu J X Y (fun R => ∃ S, Link F J k X Y L R S) := by
  induction m with
  | @leaf X Y T A o f t g =>
    apply Menu.leaf o
    intro V W v w
    obtain ⟨Z,e⟩ := adds A W
    have a := stay (RealGrid.weight X Y W)
    exact ⟨_,⟨_,.leaf o f t g v w e⟩,a,a⟩
  | join _ _ l r =>
    apply Menu.join l r
    rintro _ _ ⟨_,f⟩ ⟨_,g⟩ _ _
    exact ⟨_,.join f g⟩

theorem to_left (h : less X Y) (l : X.L p) : Y.L p :=
  CutHost.left.mp (CutHost.trans (CutHost.left.mpr l) h)

theorem to_right (h : less X Y) (r : Y.U p) : X.U p :=
  CutHost.right.mp (CutHost.trans h (CutHost.right.mpr r))

theorem grow_left (t : Tagged X T M) (o : less M Y) : Tagged X T Y :=
  ⟨t.1,fun _ u => t.2 _ (to_right o u)⟩

theorem grow_right (o : less X M) (t : Tagged M T Y) : Tagged X T Y :=
  ⟨fun _ l => t.1 _ (to_left o l),t.2⟩

def identity (X : Point) : CutHost.Same X X := fun _ => ⟨Iff.rfl,Iff.rfl⟩

theorem sameScore (x : CutHost.Same X A) (y : CutHost.Same Y B) (T : Point) :
    Dom (score X Y T) (score A B T) := by
  have carry {X A : Point} (h : CutHost.Same X A) {n : Nat} {z : Value}
      (u : Late (guess X) n z) : Late (guess A) n z := by
    obtain ⟨j,g,l,r,a,b,w,e,f⟩ := u
    exact ⟨j,g,l,r,(h _).1.mp a,(h _).2.mp b,w,e,f⟩
  apply cofinal_dom (RealGrid.weight _ _ _) (RealGrid.weight _ _ _)
  intro n
  obtain ⟨a,p⟩ := RealGrid.supply X n
  obtain ⟨b,q⟩ := RealGrid.supply Y n
  obtain ⟨c,r⟩ := RealGrid.supply T n
  exact ⟨area a b c,area a b c,⟨n,Nat.le_refl _,a,b,c,p,q,r,rfl⟩,
    ⟨n,Nat.le_refl _,a,b,c,carry x p,carry y q,r,rfl⟩,refl _⟩

theorem Menu.move (m : Menu J X Y P) (x : CutHost.Same X A) (y : CutHost.Same Y B) :
    Menu J A B P := by
  induction m generalizing A B with
  | leaf o g =>
    obtain ⟨p,l,r⟩ := o
    apply Menu.leaf ⟨p,(x _).2.mp l,(y _).1.mp r⟩
    intro T Z t j
    obtain ⟨R,w,h,u⟩ := g T Z ⟨fun _ i => t.1 _ ((x _).1.mp i),
      fun _ i => t.2 _ ((y _).2.mp i)⟩ j
    exact ⟨R,w,h.chain (sameScore x y Z),
      (sameScore (fun p => ⟨(x p).1.symm,(x p).2.symm⟩)
        (fun p => ⟨(y p).1.symm,(y p).2.symm⟩) Z).chain u⟩
  | join _ _ g l r => exact .join (l x (identity _)) (r (identity _) y) g

def Single (J : Data) (X Y : Point) (L : Family) :=
  ∃ T Z, Tagged X T Y ∧ J T Z ∧ L = score X Y Z

theorem single (J : Data) (h : less X Y) : Menu J X Y (Single J X Y) :=
  .leaf h (fun T Z t j => ⟨_,⟨T,Z,t,j,rfl⟩,stay (RealGrid.weight _ _ _),stay (RealGrid.weight _ _ _)⟩)

def Combined (P Q : Family → Prop) (S : Family) :=
  ∃ L R, P L ∧ Q R ∧ Ready L ∧ Ready R ∧ S = pair L R

theorem union_menu (p : Menu J X M P) (q : Menu J M Y Q) :
    Menu J X Y (Combined P Q) :=
  .join p q (fun _ _ l r i j => ⟨_,_,l,r,i,j,rfl⟩)

#print axioms Menu.ordered
#print axioms menu
#print axioms grow_left
#print axioms grow_right
#print axioms sameScore
#print axioms Menu.move
#print axioms single
#print axioms union_menu
end Twin
end Spike.Stack
