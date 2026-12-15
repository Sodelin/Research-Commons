import SpikeLocator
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

-- A data-valued version of the finite grid walk in CutMesh.narrow.
-- The initial enclosing rationals are explicit parameters.
structure Frame (T : Point) (k : Int) where
  low : Value
  high : Value
  left : T.L low
  right : T.U high
  narrow : ¬Sep k low high

def grid {D : Int} (c : Locator T) (d : 0<D) (big : 2*k<D) (A : Int)
    (N : Nat) (l : T.L ⟨A,D,d⟩) (r : T.U ⟨A+Int.ofNat N,D,d⟩) : Frame T k := by
  let f (i : Nat) : Value := ⟨A+Int.ofNat i,D,d⟩
  have next (i : Nat) : CutAudit.lt (f i) (f (i+1)) := by
    change (A+Int.ofNat i)*D < (A+(Int.ofNat i+1))*D
    rw [←asc,timesComm _ D,timesComm _ D]
    exact ltScale d (show A+Int.ofNat i<A+Int.ofNat i+1 from refl _)
  have near (i : Nat) : ¬Sep k (f i) (f (i+2)) := by
    intro h
    have e : A+Int.ofNat (i+2) - (A+Int.ofNat i)=2 := by
      change A+(Int.ofNat i+1+1)-(A+Int.ofNat i)=2
      rw [asc (Int.ofNat i),←asc,comm (A+Int.ofNat i),Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
      rfl
    change D*D≤k*((A+Int.ofNat (i+2))*D-(A+Int.ofNat i)*D) at h
    rw [←subTimes,e,←slide,timesComm k,timesComm (2*k) D] at h
    exact noLt (unscale d h) big

  let rec walk : (i : Nat) → PSum (T.L (f i)) (Frame T k)
    | 0 => .inl (by change T.L ⟨A+0,D,d⟩; rw [Int.add_zero]; exact l)
    | i+1 =>
      match walk i with
      | .inr t => .inr t
      | .inl h =>
        match c _ _ (next (i+1)) with
        | .inl u => .inl u
        | .inr v => .inr ⟨_,_,h,v,near i⟩
  exact match walk N with
    | .inr t => t
    | .inl h => False.elim (T.core.apart _ h r)

def bracket (c : Locator T) (l : T.L p) (r : T.U q) (hk : 0<k) : Frame T k := by
  let D₀ := 2*k+1
  let A := p.v*q.d*D₀
  let B := q.v*p.d*D₀
  let D := p.d*q.d*D₀
  have ht : 0<D₀ := tri (mulPos (SignedOrderCore.positive 1) hk) (weak (show 2*k<2*k+1 from refl _))
  have d : 0<D := mulPos (mulPos p.pos q.pos) ht
  have big : 2*k<D := by
    have u := rightScale ht (show 1≤p.d*q.d from mulPos p.pos q.pos)
    rw [Int.one_mul] at u
    exact u
  let N := (B-A).toNat
  have e : B-A=Int.ofNat N := by
    obtain ⟨n,t⟩ := Int.le.dest_sub (show A≤B from rightScale ht (weak (CutAudit.separated T.core l r)))
    change B-A=Int.ofNat n at t
    unfold N
    rw [t]
    rfl
  refine grid c d big A N ?_ ?_
  · apply (CutAudit.respect (x:=p) T.core _).1.mp l
    change p.v*(p.d*q.d*D₀)=(p.v*q.d*D₀)*p.d
    apply anti <;> simp only [slide,SignedOrderCore.switch,timesComm] <;> exact refl _
  · have eq : A+Int.ofNat N=B := by
      rw [←e,comm,Int.sub_eq_add_neg,asc,comm (-A),inverse,Int.add_zero]
    rw [eq]
    apply (CutAudit.respect (x:=q) T.core _).2.mp r
    change q.v*(p.d*q.d*D₀)=(q.v*p.d*D₀)*q.d
    apply anti <;> simp only [slide,SignedOrderCore.switch,timesComm] <;> exact refl _

theorem Frame.tube (b : Frame T k) (hk : 0<k) : Tube k (guess T) b.low := by
  obtain ⟨i,l⟩ := RealGrid.left b.left
  obtain ⟨j,r⟩ := RealGrid.right b.right
  refine ⟨i+j,?_⟩
  intro x v
  exact ⟨fun e => b.narrow (CutMesh.right hk (weak (r _ (lower_cutoff (Nat.le_add_left _ _) v))) e),
    fun e => noLt (weak (l _ (lower_cutoff (Nat.le_add_right _ _) v))) (RelationalTail.pos hk e)⟩

def extract (c : Locator T) (l : T.L p) (r : T.U q) (n : Nat) : Value :=
  (bracket c l r (k:=2*stage n) (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n))).low

theorem exact_tape (c : Locator T) (l : T.L p) (r : T.U q) : Tape T (extract c l r) :=
  fun n => (bracket c l r (k:=2*stage n)
    (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n))).tube
      (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n))

theorem representation (T : Point) :
    (Nonempty (Tests T) ↔ Nonempty (Locator T)) ∧
    (Nonempty (Locator T) ↔ ∃ s, Tape T s) := by
  have back : Nonempty (Locator T) → ∃ s, Tape T s := by
    rintro ⟨c⟩
    obtain ⟨p,l⟩ := T.left
    obtain ⟨q,r⟩ := T.right
    exact ⟨_,exact_tape c l r⟩
  have fwd : (∃ s, Tape T s) → Nonempty (Tests T) := by
    rintro ⟨_,h⟩
    exact ⟨enumerate h⟩
  have e : Nonempty (Tests T) → Nonempty (Locator T) := by
    rintro ⟨z⟩
    exact ⟨probe z⟩
  exact ⟨⟨e,fun h => fwd (back h)⟩,⟨back,fun h => e (fwd h)⟩⟩

theorem tests_cost :
    (∀ T, T.L lo → T.U hi → Tests T → ∃ Z, FromLeft step lo hi T Z) ↔ DataLPO := by
  apply Iff.trans _ tape_cost
  exact ⟨fun h _ _ l r t => h _ l r (enumerate t),
    fun h _ l r t => h _ _ l r (exact_tape (probe t) l r)⟩

-- End-to-end smoke case: a pair of Boolean cut enumerators for 0.
def origin : Tests (rat zero) where
  left p _ := decide (p.v*zero.d<zero.v*p.d)
  right q _ := decide (zero.v*q.d<q.v*zero.d)
  lower p := ⟨fun h => ⟨0,decide_eq_true h⟩,fun ⟨_,h⟩ => @of_decide_eq_true (p.v*zero.d<zero.v*p.d) _ h⟩
  upper q := ⟨fun h => ⟨0,decide_eq_true h⟩,fun ⟨_,h⟩ => @of_decide_eq_true (zero.v*q.d<q.v*zero.d) _ h⟩

#eval let v := extract (probe origin) (p:=lo) (q:=hi) (show lt lo zero by unfold lt; decide) (show lt zero hi by unfold lt; decide) 3; (v.v,v.d)
#print axioms origin
#print axioms grid
#print axioms bracket
#print axioms Frame.tube
#print axioms extract
#print axioms exact_tape
#print axioms representation
#print axioms tests_cost
end Binary
end Stair
end Twin
end Spike.Stack
