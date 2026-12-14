import TubeStrict
set_option autoImplicit false
namespace TubeDivision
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

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}

-- Neither a global radius nor an ordinary mesh cutoff occurs here.
-- S is the actual family of sums of width times completed ordinate.
inductive Ledger (Q : Field) (k : Int) : Point → Point → Family → Prop where
  | leaf {X Y Z} : less X Y →
      Close k (guess Z) (formed (guess X) (Q X) (guess Y) (Q Y)) →
      Ledger Q k X Y (score X Y Z)
  | split {X T Y Z} : less X T → less T Y → Supply (Q T) →
      Close k (guess Z) (formed (guess X) (Q X) (guess T) (Q T)) →
      Close k (guess Z) (formed (guess T) (Q T) (guess Y) (Q Y)) →
      Ledger Q k X Y (score X Y Z)
  | join {X T Y S U} : Supply (Q T) → Ledger Q k X T S →
      Ledger Q k T Y U → Ledger Q k X Y (pair S U)

theorem ready (g : Ledger Q k X Y S) : Ready S := by
  induction g with
  | leaf => exact RealGrid.weight _ _ _
  | split => exact RealGrid.weight _ _ _
  | join _ _ _ l r =>
    exact ⟨PiecewiseMesh.supply.mpr ⟨l.1,r.1⟩,PiecewiseMesh.close l.2 r.2⟩

def Sync (Q : Field) (X Y : Point) (S : Family) (hk : 0<k) :=
  ∀ n, ∃ m, ∀ x y p q, Late (guess X) m x → Late (guess Y) m y →
    Late (Q X) m p → Late (Q Y) m q →
    ∃ v, Late S n v ∧ Error hk x y (add q (neg p)) v

private theorem edge (hk : 0<k) (xy : less X Y)
    (h : Close k (guess Z) (formed (guess X) (Q X) (guess Y) (Q Y))) :
    ∃ m, ∀ x y p q v, Late (guess X) m x → Late (guess Y) m y →
      Late (Q X) m p → Late (Q Y) m q → Late (guess Z) m v →
        Error hk x y (add q (neg p)) (area x y v) := by
  obtain ⟨i,d⟩ := h
  obtain ⟨j,hj,o,e⟩ := WindowRate.wide xy
  refine ⟨i+o,?_⟩
  intro x y p q v l r a b c
  have u := Nat.le_add_right i o
  have w := Nat.le_add_left o i
  have z := RelationalTail.pos hj (e _ _ (lower_cutoff w l) (lower_cutoff w r))
  have t := (RawRatio.rising_iff (z:=RawRatio.rising x y (add q (neg p)) z) z).mp rfl
  have g := d _ _ (lower_cutoff u c) (PrimitiveRate.late.mpr
    ⟨x,p,y,q,lower_cutoff u l,lower_cutoff u a,lower_cutoff u r,lower_cutoff u b,z,t⟩)
  exact weight (weak z) t ⟨g.2,g.1⟩

private theorem combine (hk : 0<k) {o i : Value}
    (h : Error hk x t (add o (neg p)) u) (g : Error hk t y (add q (neg o)) v)
    (e : Same (add u v) i) : Error hk x y (add q (neg p)) i := by
  have r := merge h g
  have z := CrossingChord.undo (show Same o o from rfl) p q
  exact ⟨carryLe z (carryAdd e rfl) r.1,carryLe e (carryAdd z rfl) r.2⟩

theorem telescope (g : Ledger Q k X Y S) (hk : 0<k) : Sync Q X Y S hk := by
  induction g with
  | @leaf X Y Z xy h =>
    obtain ⟨i,f⟩ := edge hk xy h
    intro n
    obtain ⟨v,r⟩ := RealGrid.supply Z (n+i)
    refine ⟨n+i,?_⟩
    intro x y p q a b c d
    have t := Nat.le_add_right n i
    have s := Nat.le_add_left i n
    exact ⟨area x y v,⟨n,Nat.le_refl n,x,y,v,lower_cutoff t a,lower_cutoff t b,
      lower_cutoff t r,rfl⟩, f _ _ _ _ _ (lower_cutoff s a) (lower_cutoff s b)
        (lower_cutoff s c) (lower_cutoff s d) (lower_cutoff s r)⟩
  | @split X T Y Z xt ty sup h g =>
    obtain ⟨i,f⟩ := edge hk xt h
    obtain ⟨j,o⟩ := edge hk ty g
    intro n
    let m := n+(i+j)
    have a := Nat.le_add_right n (i+j)
    have b := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left (i+j) n)
    have c := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left (i+j) n)
    obtain ⟨t,r⟩ := RealGrid.supply T m
    obtain ⟨v,l⟩ := RealGrid.supply Z m
    obtain ⟨w,s⟩ := sup m
    refine ⟨m,?_⟩
    intro x y p q u z e d
    exact ⟨area x y v,⟨n,Nat.le_refl n,x,y,v,lower_cutoff a u,lower_cutoff a z,
      lower_cutoff a l,rfl⟩,combine hk
      (f _ _ _ _ _ (lower_cutoff b u) (lower_cutoff b r)
        (lower_cutoff b e) (lower_cutoff b s) (lower_cutoff b l))
      (o _ _ _ _ _ (lower_cutoff c r) (lower_cutoff c z)
        (lower_cutoff c s) (lower_cutoff c d) (lower_cutoff c l))
      (GaugeLedger.telescope x t y v)⟩
  | @join X T Y S U sup _ _ left right =>
    intro n
    obtain ⟨i,f⟩ := left n
    obtain ⟨j,g⟩ := right n
    obtain ⟨t,r⟩ := RealGrid.supply T (i+j)
    obtain ⟨w,s⟩ := sup (i+j)
    refine ⟨i+j,?_⟩
    intro x y p q u z e d
    have b := Nat.le_add_right i j
    have c := Nat.le_add_left j i
    obtain ⟨v,h,l⟩ := f _ _ _ _ (lower_cutoff b u) (lower_cutoff b r)
      (lower_cutoff b e) (lower_cutoff b s)
    obtain ⟨v',h',l'⟩ := g _ _ _ _ (lower_cutoff c r) (lower_cutoff c z)
      (lower_cutoff c s) (lower_cutoff c d)
    exact ⟨_,assemble h h',combine hk l l' rfl⟩

#print axioms ready
#print axioms edge
#print axioms combine
#print axioms telescope
end TubeDivision
