import AdditivePrimeOwnership1115
set_option autoImplicit false
namespace BezoutTripleTransport1120
open FreeProofAction.CertifiedCRT (JoinUnit)
open PairArithmetic (asc comm distribute distributeLeft timesComm)
open SignedOrderCore (timesSub)

def flip {a b : Int} (j : JoinUnit a b) : JoinUnit b a :=
  ⟨j.v,j.u,(comm _ _).trans j.balance⟩

private theorem swap_diff (a b c : Int) : (a-b)+(b+c)=a+c := by
  rw [Int.sub_eq_add_neg,asc a (-b) (b+c),←asc (-b) b c,
    comm (-b) b,PairArithmetic.inverse,(comm 0 c).trans (Int.add_zero c)]

/-- Under a+b=c, transport a supplied unit certificate to (a,c)
    by an exact elementary change of coefficients. -/
def right_of_sum {a b c : Int} (e : a+b=c) (j : JoinUnit a b) : JoinUnit a c :=
  ⟨j.u-j.v,j.v,by
    rw [←e,timesSub,distributeLeft,swap_diff]
    exact j.balance⟩

def left_of_sum {a b c : Int} (e : a+b=c) (j : JoinUnit a b) : JoinUnit b c :=
  right_of_sum ((comm b a).trans e) (flip j)

def diff_first {a b c : Int} (e : a+b=c) (j : JoinUnit a c) : JoinUnit a b :=
  ⟨j.u+j.v,j.v,by
    rw [distribute,asc,←distributeLeft,e]
    exact j.balance⟩

def diff_second {a b c : Int} (e : a+b=c) (j : JoinUnit b c) : JoinUnit a b :=
  flip (diff_first ((comm b a).trans e) j)

/-- Certificate existence is equivalent for all three pairs, not merely
    an implication assuming coprimality separately for each. -/
theorem all_pairs {a b c : Int} (e : a+b=c) :
    (Nonempty (JoinUnit a b) ↔ Nonempty (JoinUnit a c)) ∧
    (Nonempty (JoinUnit a b) ↔ Nonempty (JoinUnit b c)) :=
  ⟨⟨fun ⟨j⟩=>⟨right_of_sum e j⟩,fun ⟨j⟩=>⟨diff_first e j⟩⟩,
    ⟨fun ⟨j⟩=>⟨left_of_sum e j⟩,fun ⟨j⟩=>⟨diff_second e j⟩⟩⟩

/-- Both forward and inverse transports preserve the original coefficient
    data, not merely the proposition that a certificate exists. -/
theorem coefficients_roundtrip {a b c : Int} (e : a+b=c) (j : JoinUnit a b) :
    (diff_first e (right_of_sum e j)).u=j.u ∧ (diff_first e (right_of_sum e j)).v=j.v := by
  constructor
  · change j.u-j.v+j.v=j.u
    rw [Int.sub_eq_add_neg,asc,comm (-j.v) j.v,PairArithmetic.inverse,Int.add_zero]
  · rfl

/-- Any one of the three witnesses can drive the same unique-owner proof. -/
theorem ownership_from_right {p a b c : Int} (e : a+b=c) (j : JoinUnit a c) (hp : 1<p) :
    (AdditivePrimeOwnership1115.Has p a ∨ AdditivePrimeOwnership1115.Has p b ∨
      AdditivePrimeOwnership1115.Has p c) ↔ AdditivePrimeOwnership1115.Owner p a b c :=
  AdditivePrimeOwnership1115.ownership_positive e (diff_first e j) hp

#print axioms right_of_sum
#print axioms left_of_sum
#print axioms diff_first
#print axioms all_pairs
#print axioms coefficients_roundtrip
#print axioms ownership_from_right
end BezoutTripleTransport1120
