import SpikeScan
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

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

namespace Binary
variable {B₀ : Nat → Prop} {s : Nat → Value}

def Next (P : Nat → Prop) (y x : Nat) := (¬P x) ∧ y=x+1

theorem stops {P : Nat → Prop} (h : ∃ n, P n) : Acc (Next P) 0 := by
  obtain ⟨m,h⟩ := h
  have b : ∀ n i : Nat, i+n=m → Acc (Next P) i := by
    intro n
    induction n with
    | zero =>
      intro i e
      exact .intro i (fun _ k => False.elim (k.1 (show P (i+0) from e.symm ▸ h)))
    | succ n ih =>
      intro i e
      refine .intro i ?_
      rintro _ ⟨_,rfl⟩
      apply ih
      rw [Nat.succ_add]
      exact e
  exact b m 0 (Nat.zero_add m)

structure Cursor (P : Nat → Prop) (h : ∃ n, P n) where
  index : Nat
  access : Acc (Next P) index

instance cursorOrder {P : Nat → Prop} {h : ∃ n, P n} : WellFoundedRelation (Cursor P h) where
  rel := fun y x => Next P y.index x.index
  wf := by
    apply WellFounded.intro
    intro x
    have f : ∀ i, Acc (Next P) i → ∀ y : Cursor P h, y.index=i →
        Acc (fun y x : Cursor P h => Next P y.index x.index) y := by
      intro i t
      induction t with
      | intro i _ ih =>
        intro y e
        exact .intro _ (fun z r => ih _ (e ▸ r) z rfl)
    exact f _ x.access x rfl

def seek {P : Nat → Prop} {h : ∃ n, P n} (d : ∀ n, Decidable (P n)) (c : Cursor P h) :
    {n : Nat // P n} :=
  match d c.index with
  | isTrue u => ⟨_,u⟩
  | isFalse u => seek (h:=h) d ⟨c.index+1,c.access.inv ⟨u,rfl⟩⟩
termination_by c
decreasing_by exact ⟨u,rfl⟩

def locate {P : Nat → Prop} (d : ∀ n, Decidable (P n)) (h : ∃ n, P n) :
    {n : Nat // P n} := seek (h:=h) d ⟨0,stops h⟩
#print axioms stops
#print axioms seek
#print axioms locate
#eval (locate (P:=fun n => n=55) (fun _ => inferInstance) ⟨55,rfl⟩).val

-- Out-of-order deliveries and arbitrarily many repetitions are allowed.
-- No deadline, sampling function for the requested precision, or monotone
-- schedule is supplied. Only the announced error per record is trusted.
structure Feed (T : Point) (s : Nat → Value) (budget : Nat → Nat) : Prop where
  exactness : ∀ n, Tube (2*stage (budget n)) (guess T) (s n)
  unbounded : ∀ j, ∃ n, j ≤ budget n

variable {budget : Nat → Nat}

theorem finer {i j : Nat} (ij : i ≤ j) (h : Tube (2*stage j) L x) :
    Tube (2*stage i) L x := by
  have e : Int.ofNat i + Int.ofNat (j-i)=Int.ofNat j :=
    congrArg Int.ofNat (cut ij)
  have w : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←e,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  have b : 2*stage i ≤ 2*stage j := scale (SignedOrderCore.positive 1)
    (orderJoin w (refl 1))
  have lift {a b' : Value} (p : Sep (2*stage i) a b') : Sep (2*stage j) a b' :=
    tri p (rightScale ((gap _ _).mp (RelationalTail.pos
      (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive i)) p)) b)
  obtain ⟨m,t⟩ := h
  exact ⟨m,fun _ a => ⟨fun p => (t _ a).1 (lift p),fun p => (t _ a).2 (lift p)⟩⟩

def readIndex (f : Feed T s budget) (j : Nat) : {n : Nat // j ≤ budget n} :=
  locate (fun _ => inferInstance) (f.unbounded j)

def regular (f : Feed T s budget) (j : Nat) : Value := s (readIndex f j).val

theorem selected (f : Feed T s budget) : Tape T (regular f) :=
  fun j => finer (readIndex f j).property (f.exactness _)

theorem equivalence (T : Point) :
    (∃ s b, Feed T s b) ↔ ∃ s, Tape T s := by
  constructor
  · rintro ⟨s,b,f⟩
    exact ⟨_,selected f⟩
  rintro ⟨s,h⟩
  exact ⟨s,id,h,fun j => ⟨j,Nat.le_refl j⟩⟩

def AllFeeds := ∀ T s b, T.L lo → T.U hi → Feed T s b → ∃ Z, FromLeft step lo hi T Z

theorem feed_cost : AllFeeds ↔ DataLPO := by
  apply Iff.trans _ tape_cost
  exact ⟨fun h T s l r f => h T s id l r ⟨f,fun j => ⟨j,Nat.le_refl _⟩⟩,
    fun h T _ _ l r f => h T _ l r (selected f)⟩

#print axioms cursorOrder
#print axioms finer
#print axioms readIndex
#print axioms regular
#print axioms selected
#print axioms equivalence
#print axioms feed_cost
end Binary
end Stair
end Twin
end Spike.Stack
