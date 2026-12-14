import ClearedRatios
set_option autoImplicit false
namespace RawRatio
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open SignedOrderCore PairArithmetic
open GaugeReplay (matchPair pair_iff)
open MovingWindow (atom)
variable {d e w z s r x y a b : Value} {C D : Circuit}

-- The mask retains just one bit per interior quantity.
def bit (v : Value) := decide (v.v=0)
inductive Mask where
  | leaf
  | via (mid : Bool) (left right : Mask)

def erase : Circuit → Mask
  | .leaf => .leaf
  | .via e A B => .via (bit e) (erase A) (erase B)

def noRevival : Mask → Bool → Bool → Bool
  | .leaf, d, w => (!d || w)
  | .via e A B, d, w => noRevival A d e && noRevival B e w

def verify (M : Mask) (d w r : Value) :=
  noRevival M (bit d) (bit w) && matchPair (chain d r) w

private theorem reflect (Q : Prop) [dec : Decidable Q] : decide Q=true ↔ Q := by
  cases dec with
  | isTrue e => exact ⟨fun _ => e,fun _ => rfl⟩
  | isFalse e => exact ⟨(fun f => nomatch f),fun h => False.elim (e h)⟩

theorem bit_iff (d : Value) : bit d=true ↔ Zero d := by
  apply (reflect (d.v=0)).trans
  dsimp only [Zero,Same,atom]
  rw [zeroTimes,timesComm d.v 1,Int.one_mul]
  exact ⟨Eq.symm,Eq.symm⟩

private theorem and_true (l r : Bool) : (l && r)=true ↔ l=true ∧ r=true := by
  cases l <;> cases r <;> constructor
  all_goals first | exact fun ⟨e,f⟩ => by cases e;cases f;rfl
                  | exact fun _ => ⟨rfl,rfl⟩
                  | exact fun e => nomatch e

private theorem implies (l r : Bool) : (!l || r)=true ↔ (l=true → r=true) := by
  cases l with
  | false => exact ⟨(fun _ h => nomatch h),fun _ => rfl⟩
  | true => exact ⟨fun e _ => e,fun f => f rfl⟩

theorem noRevival_iff (C : Circuit) (d w : Value) :
    noRevival (erase C) (bit d) (bit w)=true ↔ Safe C d w := by
  induction C generalizing d w with
  | leaf =>
    apply (implies _ _).trans
    exact ⟨fun f h => (bit_iff w).mp (f ((bit_iff d).mpr h)),
      fun f h => (bit_iff w).mpr (f ((bit_iff d).mp h))⟩
  | via e A B ih jh =>
    apply (and_true _ _).trans
    exact ⟨fun ⟨f,g⟩ => ⟨(ih d e).mp f,(jh e w).mp g⟩,
      fun ⟨f,g⟩ => ⟨(ih d e).mpr f,(jh e w).mpr g⟩⟩

theorem verify_iff (C : Circuit) (d w r : Value) :
    verify (erase C) d w r=true ↔ Factors C d w r := by
  apply (and_true _ _).trans
  apply Iff.trans _ (eliminate C).symm
  exact ⟨fun ⟨f,g⟩ => ⟨(pair_iff _ _).mp g,(noRevival_iff C d w).mp f⟩,
    fun ⟨f,g⟩ => ⟨(noRevival_iff C d w).mpr g,(pair_iff _ _).mpr f⟩⟩

private theorem bits (h : Same d x) : bit d=bit x := by
  have c : bit d=true ↔ bit x=true := (bit_iff _).trans
    (Iff.trans ⟨fun z => same_trans z h,fun z => same_trans z h.symm⟩ (bit_iff _).symm)
  revert c
  cases bit d <;> cases bit x <;> intro c
  · rfl
  · exact c.mpr rfl
  · exact (c.mp rfl).symm
  · rfl

/-- The middle nonzero magnitudes and signs need not even agree.
    External endpoints and requested ratio may be independently recoded. -/
theorem interchangeable (h : erase C=erase D) (p : Same d x) (q : Same w y) (s : Same r z) :
    Factors C d w r ↔ Factors D x y z := by
  apply (eliminate C).trans
  apply Iff.trans _ (eliminate D).symm
  have e : Safe C d w ↔ Safe D x y := by
    apply (noRevival_iff C d w).symm.trans
    rw [h,bits p,bits q]
    exact noRevival_iff _ _ _
  have v := transport p s
  exact ⟨fun ⟨f,g⟩ => ⟨same_trans v.symm (same_trans f q),e.mp g⟩,
    fun ⟨f,g⟩ => ⟨same_trans v (same_trans f q.symm),e.mpr g⟩⟩

#print axioms bit_iff
#print axioms noRevival_iff
#print axioms verify_iff
#print axioms interchangeable

section
private def sample (x y : Int) : Mask :=
  erase (.via (atom y) (.via (atom x) .leaf .leaf) .leaf)
-- Stable zero, forbidden resurrection, vanishing tail, nonzero sign change.
#eval (verify (sample 0 0) (atom 0) (atom 0) (atom (-7)),
  verify (sample 0 1) (atom 0) (atom 0) (atom (-7)),
  verify (sample (-2) 0) (atom 1) (atom 0) (atom 0),
  verify (sample 17 (-22)) (atom 2) (atom (-6)) (atom (-3)))
end
end RawRatio
