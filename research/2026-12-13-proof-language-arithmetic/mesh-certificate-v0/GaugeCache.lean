import GaugeRecode
set_option autoImplicit false
namespace GaugeReplay
open ModulusZone (Value)
open RelationalTail (Family Lower Upper)
open AdjacentSplice (Same)
open GaugeWindow (increment)
open CutAudit (lt)

-- An arithmetic-only cache key comparator. No gcd, global denominator,
-- hash, or retained analytic obligations enter the comparison.
def matchPair (a b : Value) : Bool := decide (a.v*b.d=b.v*a.d)

def matchTree : Tree → Tree → Bool
  | .cell a b c, .cell x y z => matchPair a x && matchPair b y && matchPair c z
  | .fork a b c, .fork x y z => matchPair a x && matchTree b y && matchTree c z
  | .cell .., .fork .. => false
  | .fork .., .cell .. => false

variable {a b x y p q l u : Value} {k : Int} {s t : Tree} {P : Value → Family}

private theorem reflectMatch (Q : Prop) [d : Decidable Q] : decide Q=true ↔ Q := by
  cases d with
  | isTrue e => exact ⟨fun _ => e,fun _ => rfl⟩
  | isFalse e => exact ⟨(fun h => nomatch h),fun h => False.elim (e h)⟩

theorem pair_iff (x y : Value) : matchPair x y=true ↔ Same x y := reflectMatch _

private theorem three {x y z : Bool} : (x && y && z) = true ↔
    x=true ∧ y=true ∧ z=true := by
  cases x <;> cases y <;> cases z <;> constructor
  all_goals first | exact fun ⟨a,b,c⟩ => by cases a; cases b; cases c; rfl
                  | exact fun _ => ⟨rfl,rfl,rfl⟩
                  | exact fun e => nomatch e

theorem match_iff (s t : Tree) : matchTree s t=true ↔ Recode s t := by
  induction s generalizing t with
  | cell a b c =>
    cases t with
    | fork => exact ⟨(fun e => nomatch e),fun e => nomatch e⟩
    | cell x y z =>
      apply three.trans
      constructor
      · exact fun ⟨h,g,f⟩ => .cell ((pair_iff _ _).mp h) ((pair_iff _ _).mp g) ((pair_iff _ _).mp f)
      · intro r
        cases r with
        | cell h g f => exact ⟨(pair_iff _ _).mpr h,(pair_iff _ _).mpr g,(pair_iff _ _).mpr f⟩
  | fork a b c left right =>
    cases t with
    | cell => exact ⟨(fun e => nomatch e),fun e => nomatch e⟩
    | fork x y z =>
      apply three.trans
      constructor
      · exact fun ⟨h,g,f⟩ => .fork ((pair_iff _ _).mp h) ((left _).mp g) ((right _).mp f)
      · intro r
        cases r with
        | fork h g f => exact ⟨(pair_iff _ _).mpr h,(left _).mpr g,(right _).mpr f⟩

def reuse (s t : Tree) (x y p q a b l u : Value) : Bool :=
  matchTree s t && (matchPair x a && matchPair y b && matchPair p l) && matchPair q u

/-- Reuse one previous successful verification, including its analytic
    premise. The new packet does not rerun the summation or threshold check
    to get a new strict cut result. The cached proof must use the same P,k. -/
theorem reuse_sound (d : Valid P s x y) (ok : accept k p q (run s x y)=true)
    (m : reuse s t x y p q a b l u=true) :
    Valid P t a b ∧ accept k l u (run t a b)=true ∧
    Lower (increment P a b) l ∧ Upper (increment P a b) u ∧
    lt l (run t a b).score ∧ lt (run t a b).score u := by
  obtain ⟨r,h,e⟩ := three.mp m
  obtain ⟨f,g,w⟩ := three.mp h
  obtain ⟨v,_,_,c⟩ := replay (P:=P) (k:=k) ((match_iff s t).mp r)
    ((pair_iff _ _).mp f) ((pair_iff _ _).mp g) ((pair_iff _ _).mp w) ((pair_iff _ _).mp e)
  have new := c.symm.trans ok
  obtain ⟨lo,hi,i,j,_⟩ := sound (v.mp d) new
  exact ⟨v.mp d,new,lo,hi,i,j⟩

#print axioms pair_iff
#print axioms match_iff
#print axioms reuse_sound

section
open SignedOrderCore (positive)
open MovingWindow (atom)
private def copy (m : Int) (d : Nat) : Value :=
  ⟨m*Int.ofNat (d+1),Int.ofNat (d+1),positive d⟩
private def tiny := Tree.cell (atom (-1)) (atom 1) (atom 0)
private def dup := Tree.cell (copy (-1) 5) (copy 1 6) (copy 0 7)
#eval (reuse tiny dup (atom 0) (atom 1) (atom (-2)) (atom 3)
  (copy 0 1) (copy 1 2) (copy (-2) 3) (copy 3 4),
  matchTree tiny (.cell (copy (-1) 5) (copy 1 6) (copy 1 7)),
  matchTree tiny (.fork (atom 0) tiny tiny))
end
end GaugeReplay
