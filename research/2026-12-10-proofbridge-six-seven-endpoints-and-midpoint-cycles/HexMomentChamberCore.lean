import Std
namespace ProofBridge1345
/- The sign-resource arithmetic, not the continuous density or rank proof. -/

theorem pinned_sign_degree (q a u k m : Int)
    (hm : m = 5-q) (hbudget : 2*q-a+u ≥ k) :
    2*m-1-u+a ≤ 9-k := by omega

theorem any_tie_saves_degree (q a m : Int)
    (htie : q ≥ 1) (hs : a ≤ q) (hm : m = 5-q) :
    2*m-1+a ≤ 8 := by omega

theorem four_changes_exceed_six (a b c d : Nat)
    (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    a+b+c+d ≠ 6 := by omega

/- The choices handed to the sign check are the three free signs after
fixing the first sign, then the last endpoint is the negative of the first. -/
def signs : List (List Bool) :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => [true,a,b,c,false]
theorem eight_majority_cases : signs.eraseDups.length=8 := by decide

end ProofBridge1345
#print axioms ProofBridge1345.pinned_sign_degree
#print axioms ProofBridge1345.any_tie_saves_degree
#print axioms ProofBridge1345.four_changes_exceed_six
#print axioms ProofBridge1345.eight_majority_cases

