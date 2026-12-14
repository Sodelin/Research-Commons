import GaugeCache
import SignedQuotient
set_option autoImplicit false
namespace RawRatio
open ModulusZone (Value)
open AdjacentSplice (Same delta same_trans)
open SignedOrderCore PairArithmetic
open WindowSlope (area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open RelationalTail (Family Late)
open GaugeReplay (carryArea carryAdd matchPair pair_iff)
variable {x y f g z w a b r s : Value} {X Y F G : Family} {n : Nat}

-- No lowest terms and no division instruction. The only sign decision
-- chooses which unnormalized pair will have positive denominator.
def rising (x y w : Value) (h : x.v*y.d<y.v*x.d) : Value :=
  ⟨w.v*(y.d*x.d),w.d*delta y x,mulPos w.pos ((gap _ _).mp h)⟩

def divide (x y w : Value) : Option Value :=
  if h : x.v*y.d<y.v*x.d then some (rising x y w h)
  else if d : y.v*x.d<x.v*y.d then some (rising y x (neg w) d)
  else none

def Fits (o : Option Value) (z : Value) : Prop := ∃ r, o=some r ∧ Same z r

theorem rising_iff (h : x.v*y.d<y.v*x.d) :
    Same z (rising x y w h) ↔ Same (area x y z) w := by
  dsimp only [Same,rising,area]
  constructor <;> intro e <;> simp only [slide,switch,timesComm] at e ⊢ <;> exact e

private theorem turn (x y z w : Value) :
    Same (area y x z) (neg w) ↔ Same (area x y z) w := by
  dsimp only [Same,area,delta,OrientedCut.neg]
  have nt (i j : Int) : (-i)*j = -(i*j) := by rw [timesComm,timesNeg,timesComm]
  rw [timesComm x.d y.d,←diff (x.v*y.d),nt,nt,nt]
  exact ⟨fun e => by have q := congrArg Neg.neg e; rw [Int.neg_neg,Int.neg_neg] at q; exact q,
    fun e => congrArg Neg.neg e⟩

private theorem pos (g : x.v*y.d<y.v*x.d) : ¬Same x y :=
  fun h => noLt (by rw [show x.v*y.d=y.v*x.d from h]; exact refl _) g

private theorem some_iff : Fits (some r) z ↔ Same z r := by
  constructor
  · rintro ⟨v,e,f⟩
    cases e
    exact f
  exact fun h => ⟨r,rfl,h⟩

/-- Total specification: all representatives of precisely the unique
    quotient when the displacement is nonzero; no witness at coincidence. -/
theorem spec : Fits (divide x y w) z ↔ ¬Same x y ∧ Same (area x y z) w := by
  unfold divide
  split
  next h =>
    apply some_iff.trans
    apply (rising_iff h).trans
    exact ⟨fun e => ⟨pos h,e⟩,And.right⟩
  next h =>
    split
    next d =>
      apply some_iff.trans
      apply (rising_iff d).trans
      apply (turn x y z w).trans
      exact ⟨fun e => ⟨fun q => pos d q.symm,e⟩,And.right⟩
    next d =>
      exact ⟨(fun ⟨_,e,_⟩ => nomatch e),fun v => False.elim (v.1 (anti (order d) (order h)))⟩

theorem zero : divide x y w = none ↔ Same x y := by
  unfold divide
  split
  next h => exact ⟨(fun e => nomatch e),fun e => False.elim (pos h e)⟩
  next h =>
    split
    next d => exact ⟨(fun e => nomatch e),fun e => False.elim (pos d e.symm)⟩
    next d => exact ⟨fun _ => anti (order d) (order h),fun _ => rfl⟩

theorem unique {o : Option Value} (v : Fits o z) (t : Fits o w) : Same z w := by
  obtain ⟨_,rfl,e⟩ := v
  exact same_trans e (some_iff.mp t).symm

theorem exchange (h : Same x a) (g : Same y b) (p : Same w r) (q : Same z s)
    (c : Fits (divide x y w) z) : Fits (divide a b r) s := by
  obtain ⟨n,e⟩ := spec.mp c
  exact spec.mpr ⟨fun bad => n (same_trans (same_trans h bad) g.symm),
    same_trans (carryArea h g q).symm (same_trans e p)⟩

def test (o : Option Value) (z : Value) : Bool :=
  match o with
  | none => false
  | some v => matchPair z v

theorem test_iff (o : Option Value) (z : Value) : test o z=true ↔ Fits o z := by
  cases o with
  | none => exact ⟨(fun e => nomatch e),fun ⟨_,e,_⟩ => nomatch e⟩
  | some v => exact (pair_iff z v).trans some_iff.symm

-- Exact finite stage of the existing asynchronous derivative relation.
theorem rate_iff : SignedQuotient.rate X F Y G n z ↔
    ∃ x f y g, Late X n x ∧ Late F n f ∧ Late Y n y ∧ Late G n g ∧
      test (divide x y (add g (neg f))) z=true := by
  constructor
  · rintro ⟨x,f,y,g,i,j,p,q,e⟩
    exact ⟨x,f,y,g,i,j,p,q,(test_iff _ _).mpr (spec.mpr e)⟩
  rintro ⟨x,f,y,g,i,j,p,q,e⟩
  exact ⟨x,f,y,g,i,j,p,q,spec.mp ((test_iff _ _).mp e)⟩

#print axioms rising_iff
#print axioms spec
#print axioms zero
#print axioms unique
#print axioms exchange
#print axioms test_iff
#print axioms rate_iff

theorem recode_test (h : Same x a) (g : Same y b) (p : Same w r) (q : Same z s) :
    test (divide x y w) z = true ↔ test (divide a b r) s = true :=
  (test_iff _ _).trans (Iff.trans
    ⟨exchange h g p q,exchange h.symm g.symm p.symm q.symm⟩ (test_iff _ _).symm)

theorem exists_ratio (h : ¬Same x y) (w : Value) : ∃ v, Fits (divide x y w) v := by
  cases e : divide x y w with
  | none => exact False.elim (h (zero.mp e))
  | some v => exact ⟨v,some_iff.mpr rfl⟩

#print axioms recode_test
#print axioms exists_ratio
section
open MovingWindow (atom)
private def half : Value := ⟨1,2,positive 1⟩
private def dup : Value := ⟨3,6,positive 5⟩
#eval (test (divide half dup (atom 0)) (atom 0),
  test (divide (atom 2) half (atom 3)) (atom (-2)),
  test (divide (atom 2) dup (atom 3)) ⟨-8,4,positive 3⟩,
  test (divide half (atom 2) (atom 3)) (atom (-2)))
end
end RawRatio
