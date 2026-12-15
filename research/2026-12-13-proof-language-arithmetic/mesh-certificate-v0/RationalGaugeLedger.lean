import PairedDriftFTC
set_option autoImplicit false
namespace RationalGaugeLedger
open ModulusZone (Value)
open AdjacentSplice (Same Sat same_trans)
open RelationalTail (Family Supply Cauchy Late Lower Upper)
open EndpointMotion (add)
open OrientedCut (neg)
open CoordinateStocks (Native)
open ArbitraryTag (Table)
open WindowAddition (left right window)
open ReverseWindow (Cell Ledger Remainder)
open WindowSlope (le)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
variable {G : Value → Value → Prop} {a b : Value}

def shifted (Q : Int) (f : Nat → Int) (c : Value) (i : Nat) :=
  f i*c.d+c.v*Q

private theorem shift_sub (Q : Int) (f : Nat → Int) (c : Value) (i k : Nat) :
    shifted Q f c i-shifted Q f c k=(f i-f k)*c.d := by
  unfold shifted
  rw [Int.sub_eq_add_neg,flipSum,shuffle,PairArithmetic.inverse,Int.add_zero,
    ←Int.sub_eq_add_neg,subTimes]

theorem ledger_shift {p : Native} {j Q : Int} {f : Nat → Int} {A : Table (Sat G) p}
    (v : Ledger A j Q f) (c : Value) : Ledger A j (Q*c.d) (shifted Q f c) := by
  intro i hi
  obtain ⟨a,b⟩ := v i hi
  have l := rightScale c.pos a
  have r := rightScale c.pos b
  unfold Cell
  rw [shift_sub]
  constructor
  · simpa only [subTimes,timesSub,slide,timesComm,switch] using l
  simpa only [subTimes,timesSub,slide,timesComm,switch] using r

def Joint := Nat → Value → Value → Prop

def Increment (J : Joint) : Family := fun n w=>∃ l r,J n l r ∧ Same w (add r (neg l))

def Transport (J : Joint) (D : Family) : Joint := fun n u v=>
  ∃ l r c,J n l r ∧ D n c ∧ Same u (add l c) ∧ Same v (add r c)

def PairedRemainder (G : Value → Value → Prop) (a b : Value) (J : Joint) :=
  ∀ j : Int,0<j → ∃ n : Nat,∀ p : Native,Same (left p) a → Same (right p) b →
    ∀ A : Table (Sat G) p,(Int.ofNat n+1)*A.h<p.stock →
    ∀ m : Nat,∃ Q : Int,∃ q : 0<Q,∃ f : Nat → Int,Ledger A j Q f ∧
      J m ⟨f 0,Q,q⟩ ⟨f p.last,Q,q⟩

/-- Shifting by a rational with unrelated denominator only enlarges the
    existing ledger stock; actual mesh/cell premises are unmodified. -/
theorem shift_paired {J : Joint} {D : Family}
    (h : PairedRemainder G a b J) (drift : ∀ m,∃ c,D m c) :
    PairedRemainder G a b (Transport J D) := by
  intro j hj
  obtain ⟨n,u⟩ := h j hj
  refine ⟨n,?_⟩
  intro p pa pb A mesh m
  obtain ⟨Q,q,f,v,w⟩ := u p pa pb A mesh m
  obtain ⟨c,z⟩ := drift m
  exact ⟨Q*c.d,mulPos q c.pos,shifted Q f c,ledger_shift v c,_,_,c,w,z,rfl,rfl⟩

private theorem same_increment {Q : Int} (q : 0<Q) (u v : Int) :
    Same ⟨v-u,Q,q⟩ (add ⟨v,Q,q⟩ (neg ⟨u,Q,q⟩)) := by
  dsimp only [Same,add,OrientedCut.neg,AdjacentSplice.plus]
  rw [subTimes,Int.sub_eq_add_neg,timesComm (-u),timesNeg,timesComm Q u,distributeLeft,
    timesComm (-(u*Q)),timesNeg,timesComm Q (u*Q),slide,slide]

theorem project {J : Joint} (h : PairedRemainder G a b J) :
    Remainder G a b (Increment J) := by
  intro j hj
  obtain ⟨n,f⟩ := h j hj
  refine ⟨n,?_⟩
  intro p pa pb A mesh m
  obtain ⟨Q,q,s,c,v⟩ := f p pa pb A mesh m
  exact ⟨Q,q,s,c,_,⟨m,Nat.le_refl _,_,_,v,rfl⟩,same_increment q _ _⟩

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


theorem increment_exact (J : Joint) (D : Family) (drift : ∀ m,∃ c,D m c) (n : Nat) (w : Value) :
    Increment (Transport J D) n w ↔ Increment J n w := by
  constructor
  · rintro ⟨l,r,⟨x,y,c,q,_,a,b⟩,v⟩
    exact ⟨x,y,q,same_trans v (same_trans (GaugeReplay.carryAdd b (negSame a)) (cancel _ _ _))⟩
  rintro ⟨x,y,q,r⟩
  obtain ⟨c,h⟩ := drift n
  exact ⟨add x c,add y c,⟨x,y,c,q,h,rfl,rfl⟩,same_trans r (cancel _ _ _).symm⟩

theorem reverse_invariant {J : Joint} {D : Family} (ab : le a b)
    (h : PairedRemainder G a b J) (drift : ∀ m,∃ c,D m c)
    (c : Cauchy (Increment J)) (s : Supply (window G a b)) :
    PairedRemainder G a b (Transport J D) ∧ Supply (Increment (Transport J D)) ∧
    CutShape.IsCut (window G a b) ∧
    ∀ q, (Lower (window G a b) q ↔ Lower (Increment (Transport J D)) q) ∧
      (Upper (window G a b) q ↔ Upper (Increment (Transport J D)) q) := by
  have l := shift_paired h drift
  have cc : Cauchy (Increment (Transport J D)) := by
    intro j hj
    obtain ⟨n,h⟩ := c j hj
    refine ⟨n,?_⟩
    rintro x y ⟨i,p,u⟩ ⟨k,q,v⟩
    exact h x y ⟨i,p,(increment_exact J D drift i x).mp u⟩
      ⟨k,q,(increment_exact J D drift k y).mp v⟩
  obtain ⟨v,_,z,t⟩ := RelationalIncrementFTC.reverse ab (project l) cc s
  exact ⟨l,v,z,t⟩

def Witness (F : Family) : Joint := fun n l r=>∃ v,Late F n v ∧ Same (add r (neg l)) v

theorem pair_any {F : Family} (h : Remainder G a b F) : PairedRemainder G a b (Witness F) := by
  intro j hj
  obtain ⟨n,p⟩ := h j hj
  refine ⟨n,?_⟩
  intro mesh a' b' A cut m
  obtain ⟨Q,q,f,g,v,s,e⟩ := p mesh a' b' A cut m
  exact ⟨Q,q,f,g,v,s,same_trans (same_increment q _ _).symm e⟩

theorem reverse_any {F D : Family} (ab : le a b) (p : Remainder G a b F)
    (drift : ∀ m,∃ c,D m c) (c : Cauchy F) (s : Supply (window G a b)) :
    PairedRemainder G a b (Transport (Witness F) D) ∧
    CutShape.IsCut (window G a b) ∧
    ∀ q,(Lower (window G a b) q ↔ Lower F q) ∧
      (Upper (window G a b) q ↔ Upper F q) := by
  have z := shift_paired (pair_any p) drift
  have k : RelationalIncrementFTC.Refines (Increment (Transport (Witness F) D)) F := by
    intro m
    refine ⟨m,?_⟩
    rintro r ⟨i,l,u,v,h⟩
    obtain ⟨x,y,⟨w,q,g⟩,e⟩ := (increment_exact (Witness F) D drift i r).mp ⟨u,v,h⟩
    exact ⟨w,RelationalTail.lower_cutoff l q,same_trans e g⟩
  obtain ⟨_,_,d,e⟩ := RelationalIncrementFTC.reverse ab
    (RelationalIncrementFTC.remainder_transport k (project z)) c s
  exact ⟨z,d,e⟩

#print axioms pair_any
#print axioms reverse_any
#print axioms ledger_shift
#print axioms shift_paired
#print axioms project
#print axioms increment_exact
#print axioms reverse_invariant
end RationalGaugeLedger

