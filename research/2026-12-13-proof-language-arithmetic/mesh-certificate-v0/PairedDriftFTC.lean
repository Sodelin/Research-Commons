import RelationalIncrementFTC
import SpikeBudget
import GaugeRecode
set_option autoImplicit false
namespace PairedDriftFTC
open ModulusZone (Value)
open AdjacentSplice (Same same_trans Sat)
open RelationalTail (Family Supply Cauchy Late Sep)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowAddition (window left right)
open MovingWindow (atom)
open CoordinateStocks (Native)
open ArbitraryTag (Table)
open WindowSlope (le)
open ReverseWindow (Cell Ledger Remainder)
open SignedOrderCore PairArithmetic

def unitGraph (_ v : Value) := v=atom 1

def Paired (drift : Nat → Int → Prop) (a b : Value) (n : Nat) (l r : Value) :=
  ∃ s,drift n s ∧ Same l (add a (atom s)) ∧ Same r (add b (atom s))

def increment (drift : Nat → Int → Prop) (a b : Value) : Family :=
  fun n v=>∃ l r,Paired drift a b n l r ∧ Same v (add r (neg l))

private theorem negAdd (u v : Value) : neg (add u v)=add (neg u) (neg v) := by
  have ext {x y : Value} (v : x.v=y.v) (d : x.d=y.d) : x=y := by
    cases x;cases y;dsimp only at v d;cases v;cases d;rfl
  apply @ext (neg (add u v)) (add (neg u) (neg v)) _ rfl
  dsimp only [OrientedCut.neg,add,AdjacentSplice.plus]
  rw [flipSum,timesComm (-u.v),timesComm (-v.v),timesNeg,timesNeg,timesComm v.d u.v,timesComm u.d v.v]

private theorem negSame {x y : Value} (e : Same x y) : Same (neg x) (neg y) := by
  change (-x.v)*y.d=(-y.v)*x.d
  rw [timesComm (-x.v),timesComm (-y.v),timesNeg,timesNeg,timesComm y.d,timesComm x.d]
  exact congrArg Neg.neg e

private theorem cancel (a b s : Value) :
    Same (add (add b s) (neg (add a s))) (add b (neg a)) := by
  have z : Same (add s (neg s)) (atom 0) := by
    dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,atom]
    rw [timesComm (-s.v),timesNeg,timesComm s.d,PairArithmetic.inverse,zeroTimes,zeroTimes]
  rw [negAdd,Spike.Stack.exchange]
  have e := GaugeReplay.carryAdd (show Same (add b (neg a)) (add b (neg a)) from rfl) z
  rw [Spike.Stack.symV _ (atom 0),Spike.Stack.ze] at e
  exact e

theorem exact {D : Nat → Int → Prop} {a b v : Value} {n : Nat} :
    increment D a b n v → Same v (add b (neg a)) := by
  rintro ⟨l,r,⟨s,_,pa,pb⟩,h⟩
  exact same_trans h (same_trans (GaugeReplay.carryAdd pb (negSame pa)) (cancel _ _ _))

theorem cauchy (D : Nat → Int → Prop) (a b : Value) : Cauchy (increment D a b) := by
  intro j hj
  refine ⟨0,?_⟩
  rintro u v ⟨_,_,p⟩ ⟨_,_,q⟩ h
  exact noLt (refl _) (RelationalTail.pos hj (GaugeReplay.carrySep (exact q) (exact p) h))

private theorem ends {Q : Int} (q : 0<Q) {u w : Int} {x y : Value}
    (l : Same x ⟨u,Q,q⟩) (r : Same y ⟨w,Q,q⟩) :
    Same ⟨w-u,Q,q⟩ (add y (neg x)) := by
  change x.v*Q=u*x.d at l
  change y.v*Q=w*y.d at r
  change (w-u)*(y.d*x.d)=(y.v*x.d + -x.v*y.d)*Q
  rw [timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg,
    subTimes,subTimes,←slide w,timesComm y.d x.d,←slide u,←l,←r]
  rw [slide y.v,timesComm Q x.d,←slide y.v,slide x.v,timesComm Q y.d,←slide x.v]

private theorem shift_node (Q : Int) (q : 0<Q) (v s : Int) :
    Same ⟨v+s*Q,Q,q⟩ (add ⟨v,Q,q⟩ (atom s)) := by
  change (v+s*Q)*(Q*1)=(v*1+s*Q)*Q
  rw [timesComm Q 1,Int.one_mul,timesComm v 1,Int.one_mul]

/-- A single chosen gauge value is shared by every node of the ledger.
    It may vary arbitrarily with the requested endpoint depth. -/
theorem paired_ledger (D : Nat → Int → Prop) (available : ∀ m,∃ s,D m s)
    (a b : Value) (j : Int) (p : Native) (pa : Same (left p) a) (pb : Same (right p) b)
    (A : Table (Sat unitGraph) p) (m : Nat) :
    ∃ f : Nat → Int,Ledger A j p.stock f ∧
      Paired D a b m ⟨f 0,p.stock,p.stockPos⟩ ⟨f p.last,p.stock,p.stockPos⟩ := by
  obtain ⟨s,v⟩ := available m
  refine ⟨fun i=>p.node i+s*p.stock,?_,s,v,?_,?_⟩
  · intro i h
    obtain ⟨_,z,g,_,e⟩ := A.valid i h
    change z=atom 1 at g
    subst z
    change (1:Int)*A.S=A.val i*1 at e
    rw [Int.one_mul,timesComm (A.val i) 1,Int.one_mul] at e
    unfold Cell
    dsimp only
    have gone (x y c : Int) : x+c-(y+c)=x-y := by
      rw [Int.sub_eq_add_neg,flipSum,shuffle,PairArithmetic.inverse,Int.add_zero]
      rfl
    rw [←e,gone,slide,timesComm p.stock A.S,diag,Int.mul_zero]
    have nn : 0≤p.node (i+1)-p.node i := by
      change Int.NonNeg ((p.node (i+1)-p.node i)-0)
      rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
      exact p.ordered i h
    have q := rightScale (mulPos A.pos p.stockPos) nn
    rw [zeroTimes] at q
    exact ⟨q,q⟩
  · exact same_trans (shift_node _ _ _ _) (GaugeReplay.carryAdd pa rfl)
  · exact same_trans (shift_node _ _ _ _) (GaugeReplay.carryAdd pb rfl)

theorem remainder (D : Nat → Int → Prop) (available : ∀ m,∃ s,D m s) (a b : Value) :
    Remainder unitGraph a b (increment D a b) := by
  intro j _
  refine ⟨0,?_⟩
  intro p pa pb A _ m
  obtain ⟨f,h,q⟩ := paired_ledger D available a b j p pa pb A m
  refine ⟨p.stock,p.stockPos,f,h,_,⟨m,Nat.le_refl _,_,_,q,rfl⟩,?_⟩
  exact (ends p.stockPos rfl rfl)

def marginal (a : Value) : Family := fun _ v=>∃ s : Int,Same v (add a (atom s))

theorem marginal_not_cauchy (a : Value) : ¬Cauchy (marginal a) := by
  intro c
  obtain ⟨n,h⟩ := c 1 (positive 0)
  have e : Sep 1 (add a (atom 0)) (add a (atom 1)) := by
    rw [Spike.Stack.symV a (atom 0),Spike.Stack.symV a (atom 1)]
    exact (FamilyFTC.shiftSep _ _ _ _).mpr (show Sep 1 (atom 0) (atom 1) from refl _)
  exact h _ _ ⟨n,Nat.le_refl _,1,rfl⟩ ⟨n,Nat.le_refl _,0,rfl⟩ e

theorem reverse_correlated (D : Nat → Int → Prop) (available : ∀ m,∃ s,D m s)
    {a b : Value} (ab : le a b) (s : Supply (window unitGraph a b)) :
    ∀ q, (RelationalTail.Lower (window unitGraph a b) q ↔ RelationalTail.Lower (increment D a b) q) ∧
      (RelationalTail.Upper (window unitGraph a b) q ↔ RelationalTail.Upper (increment D a b) q) :=
  (RelationalIncrementFTC.reverse ab (remainder D available a b) (cauchy D a b) s).2.2.2

def rising (n : Nat) (s : Int) := s=Int.ofNat n
def observed (D : Nat → Int → Prop) (a : Value) : Family :=
  fun n v=>∃ s,D n s ∧ Same v (add a (atom s))

theorem rising_not_cauchy (a : Value) : ¬Cauchy (observed rising a) := by
  intro c
  obtain ⟨n,h⟩ := c 1 (positive 0)
  have step : Sep 1 (atom (Int.ofNat n)) (atom (Int.ofNat (n+1))) := by
    change (1:Int)*1≤1*(Int.ofNat (n+1)*1-Int.ofNat n*1)
    rw [Int.one_mul,timesComm (Int.ofNat (n+1)) 1,Int.one_mul,
      timesComm (Int.ofNat n) 1,Int.one_mul,Int.one_mul]
    change (1:Int)≤Int.ofNat n+1-Int.ofNat n
    rw [comm (Int.ofNat n) 1,Int.sub_eq_add_neg,asc,PairArithmetic.inverse,Int.add_zero]
    exact refl _
  have e : Sep 1 (add a (atom (Int.ofNat n))) (add a (atom (Int.ofNat (n+1)))) := by
    rw [Spike.Stack.symV a (atom (Int.ofNat n)),Spike.Stack.symV a (atom (Int.ofNat (n+1)))]
    exact (FamilyFTC.shiftSep _ _ _ _).mpr step
  exact h _ _ ⟨n+1,Nat.le_succ _,_,rfl,rfl⟩ ⟨n,Nat.le_refl _,_,rfl,rfl⟩ e

theorem reverse_rising {a b : Value} (ab : le a b) :
    Supply (increment rising a b) ∧ Cauchy (window unitGraph a b) ∧ CutShape.IsCut (window unitGraph a b) ∧
    ∀ q, (RelationalTail.Lower (window unitGraph a b) q ↔ RelationalTail.Lower (increment rising a b) q) ∧
      (RelationalTail.Upper (window unitGraph a b) q ↔ RelationalTail.Upper (increment rising a b) q) := by
  have s := WindowAddition.supplied (WindowSupply.every (G:=unitGraph) ab
    (fun t _ _=>⟨atom 1,t,atom 1,rfl,rfl,rfl⟩))
  exact RelationalIncrementFTC.reverse ab (remainder rising (fun n=>⟨Int.ofNat n,rfl⟩) a b) (cauchy _ _ _) s

#print axioms rising_not_cauchy
#print axioms reverse_rising
#print axioms exact
#print axioms cauchy
#print axioms paired_ledger
#print axioms remainder
#print axioms marginal_not_cauchy
#print axioms reverse_correlated
end PairedDriftFTC

