import CircleChoice
set_option autoImplicit false
namespace CircleChoice
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Family Late Supply Cauchy Lower Upper)
open CircleChart (Vertex UnitVertex)
open MovingWindow (atom Near)
open MixedMesh (stage)
open CutHost (Point)
variable {x y : Value} {k : Int} {n m : Nat} {s : Nat → Value}

private theorem stageLe (h : n≤m) : stage n ≤ stage m := by
  have r : Int.ofNat n+Int.ofNat (m-n)=Int.ofNat m := congrArg Int.ofNat (cut h)
  have g : Int.ofNat n ≤ Int.ofNat m := by
    change Int.NonNeg (Int.ofNat m-Int.ofNat n)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)


open CircleChart (sq)
def size (i : Nat) := 4*stage i
theorem size_pos (i : Nat) : 0<size i :=
  mulPos (SignedOrderCore.positive 3) (SignedOrderCore.positive i)

def base : Vertex := ⟨(1,0),1,SignedOrderCore.positive 0⟩
def tip (i : Nat) (b : Bool) : Vertex :=
  let D := size i
  ⟨(D*D-1,if b then 2*D else -(2*D)),1+D*D,
    CircleChart.stock_pos (SignedOrderCore.positive 0) (weak (mulPos (size_pos i) (size_pos i)))⟩

theorem unit_tip (i : Nat) (b : Bool) : UnitVertex (tip i b) := by
  let D := size i
  have r : sq (if b then 2*D else -(2*D))=sq (2*D) := by
    cases b
    · change -(2*D)* -(2*D)=(2*D)*(2*D)
      rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg]
    rfl
  change sq (D*D-1)+sq (if b then 2*D else -(2*D))=sq (1+D*D)
  rw [r]
  have e := CircleChart.unit (⟨1,D,size_pos i⟩ : Value)
  dsimp only [CircleChart.X,CircleChart.Y,SimplePole.mag] at e
  rw [Int.one_mul,timesComm D 1,Int.one_mul] at e
  exact e

private theorem one (u : Int) : u*1=u := by rw [timesComm,Int.one_mul]
private theorem bound {i : Nat} (h : n≤i) :
    2*stage n*2 < 1+size i*size i ∧
    2*stage n*(2*size i) < 1+size i*size i := by
  have a : 2*stage n*2≤size i := by
    rw [timesComm _ 2,←slide]
    exact scale (SignedOrderCore.positive 3) (stageLe h)
  have b := rightScale (size_pos i) a
  rw [slide (2*stage n)] at b
  have c := rightScale (size_pos i) (show 1≤size i from size_pos i)
  rw [Int.one_mul] at c
  have v : size i*size i<1+size i*size i := by rw [comm 1]; exact refl _
  exact ⟨weakStrict (tri a c) v,weakStrict b v⟩

private theorem swap {u d : Int} (g : 0<u) (h : 0<d) : -u<d := by
  have q := negOrder (weak g)
  rw [Int.neg_zero] at q
  exact weakStrict q h

theorem close (h : n≤m) (b : Bool) :
    Near (2*stage n) (first base) (first (tip m b)) ∧
    Near (2*stage n) (second base) (second (tip m b)) := by
  obtain ⟨x,y⟩ := bound h
  have t := (tip m b).pos
  have k := mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n)
  have a : 1+size m*size m - (size m*size m-1) = 2 := by
    rw [Int.sub_eq_add_neg,diff,Int.sub_eq_add_neg,shuffle,PairArithmetic.inverse,Int.add_zero]
    rfl
  constructor
  · dsimp only [Near,RelationalTail.Sep,first,base,tip]
    rw [Int.one_mul,one,one,←diff,a,timesNeg]
    exact ⟨fun e => noLt e (swap (mulPos k (SignedOrderCore.positive 1)) t),fun e => noLt e x⟩
  have g := swap (mulPos k (mulPos (SignedOrderCore.positive 1) (size_pos m))) t
  dsimp only [Near,RelationalTail.Sep,second,base,tip]
  rw [Int.one_mul,one,one,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
      Int.sub_eq_add_neg,comm 0,Int.add_zero]
  cases b
  · change (¬1+size m*size m≤2*stage n* -(2*size m)) ∧ (¬1+size m*size m≤2*stage n* - -(2*size m))
    rw [Int.neg_neg,timesNeg]
    exact ⟨fun e => noLt e g,fun e => noLt e y⟩
  change (¬1+size m*size m≤2*stage n*(2*size m)) ∧ (¬1+size m*size m≤2*stage n* -(2*size m))
  rw [timesNeg]
  exact ⟨fun e => noLt e y,fun e => noLt e g⟩

#print axioms unit_tip
#print axioms close

def scan (f : Nat → Option Bool) : Nat → Option (Nat × Bool)
  | 0 => none
  | i+1 => match scan f i with
    | some p => some p
    | none => (f i).map (fun b => (i,b))

variable {f : Nat → Option Bool} {b : Bool} {j : Nat}
theorem hold (e : scan f n=some (j,b)) (h : n≤m) : scan f m=some (j,b) := by
  induction h with
  | refl => exact e
  | step _ t => rw [scan,t]

theorem found (e : scan f n=some (j,b)) : f j=some b := by
  induction n with
  | zero => cases e
  | succ n ih =>
    rw [scan] at e
    cases h : scan f n with
    | some p => rw [h] at e; exact ih (h.trans e)
    | none =>
      rw [h] at e
      cases u : f n with
      | none => rw [u] at e;cases e
      | some r => rw [u] at e; cases e;exact u

theorem quiet (e : scan f n=none) (u : f j=some b) : n≤j := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [scan] at e
    cases h : scan f n with
    | some p => rw [h] at e;cases e
    | none =>
      rw [h] at e
      rcases Nat.eq_or_lt_of_le (ih h) with g|g
      · subst j; rw [u] at e;cases e
      exact g

def path (f : Nat → Option Bool) (i : Nat) : Vertex :=
  match scan f i with
  | none => base
  | some (j,b) => tip j b

theorem settled (e : scan f n=some (j,b)) (h : n≤m) : path f m=tip j b := by
  unfold path
  rw [hold e h]

private theorem still (x : Value) (n : Nat) : Near (2*stage n) x x := by
  have h : ¬Sep (2*stage n) x x := fun e => noLt (refl _)
    (RelationalTail.pos (mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive n)) e)
  exact ⟨h,h⟩

theorem pace (f : Nat → Option Bool) (h : n≤m) :
    Near (2*stage n) (first (path f n)) (first (path f m)) ∧
    Near (2*stage n) (second (path f n)) (second (path f m)) := by
  cases e : scan f n with
  | some w =>
    obtain ⟨i,b⟩ := w
    rw [settled e h,settled e (Nat.le_refl _)]
    exact ⟨still _ _,still _ _⟩
  | none =>
    unfold path
    rw [e]
    cases q : scan f m with
    | none => exact ⟨still _ _,still _ _⟩
    | some v =>
      obtain ⟨i,b⟩ := v
      exact close (quiet e (found q)) b

def input (f : Nat → Option Bool) : Input where
  v := path f
  unit n := by
    unfold path
    cases scan f n with
    | none => exact (show UnitVertex base from rfl)
    | some v => exact unit_tip _ _
  fx := fun _ _ h => (pace f h).1
  fy := fun _ _ h => (pace f h).2

theorem seen (u : f j=some b) :
    ∃ i a, scan f (j+1)=some (i,a) ∧ f i=some a := by
  cases e : scan f (j+1) with
  | none => exact False.elim (Nat.not_succ_le_self _ (quiet e u))
  | some v =>
    obtain ⟨i,a⟩ := v
    exact ⟨i,a,rfl,found e⟩

private theorem gapSep (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

theorem force (e : scan f n=some (j,b)) (a : Bool)
    (h : Side (input f).vertical a) : a=b := by
  have g := mulPos (SignedOrderCore.positive 1) (size_pos j)
  have v {m : Nat} {y : Value} (u : n≤m) (t : y=second ((input f).v m)) : y=second (tip j b) :=
    t.trans (congrArg second (settled e u))
  cases a <;> cases b
  · rfl
  · have r : CutAudit.lt (atom 0) (second (tip j true)) := by
      change 0*(1+size j*size j)<(2*size j)*1
      rw [zeroTimes,one];exact g
    apply False.elim
    apply h
    refine ⟨_,mulPos (atom 0).pos (tip j true).pos,n,?_⟩
    rintro y ⟨m,u,t⟩
    rw [v u t];exact gapSep r
  · have r : CutAudit.lt (second (tip j false)) (atom 0) := by
      change -(2*size j)*1<0*(1+size j*size j)
      rw [zeroTimes,one]
      apply (gap _ _).mpr
      rw [Int.sub_eq_add_neg,Int.neg_neg,comm 0,Int.add_zero];exact g
    apply False.elim
    apply h
    refine ⟨_,mulPos (tip j false).pos (atom 0).pos,n,?_⟩
    rintro y ⟨m,u,t⟩
    rw [v u t];exact gapSep r
  rfl

#print axioms hold
#print axioms found
#print axioms quiet
#print axioms pace
#print axioms seen
#print axioms force

-- Even a single weak sign decision on the vertical coordinate of this
-- restricted family suffices. No full circle inverse is requested.
def Vertical := ∀ f, ∃ b, Side (input f).vertical b

theorem necessary (h : Vertical) : LLPO := by
  intro P Q d r apart
  let f := fun i => @ite (Option Bool) (P i) (d i) (some true)
    (@ite (Option Bool) (Q i) (r i) (some false) none)
  have plus {i} (p : P i) : f i=some true := if_pos p
  have minus {i} (q : Q i) : f i=some false := by
    unfold f
    rw [if_neg (show ¬P i from fun p => apart i i p q),if_pos q]
  obtain ⟨a,g⟩ := h f
  cases a with
  | false =>
    apply Or.inl
    intro j p
    obtain ⟨i,b,e,u⟩ := seen (plus p)
    have t := force e false g
    subst b
    unfold f at u
    cases d i with
    | isTrue z => rw [if_pos z] at u;cases u
    | isFalse z =>
      rw [if_neg z,if_neg (show ¬Q i from apart j i p)] at u
      cases u
  | true =>
    apply Or.inr
    intro j q
    obtain ⟨i,b,e,u⟩ := seen (minus q)
    have t := force e true g
    subst b
    unfold f at u
    rw [if_neg (show ¬P i from fun p => apart i j p q)] at u
    cases r i with
    | isTrue z => rw [if_pos z] at u;cases u
    | isFalse z => rw [if_neg z] at u;cases u

theorem exact_cost : Quadrants ↔ LLPO := by
  constructor
  · intro q
    apply necessary
    intro f
    obtain ⟨_,b,_,h⟩ := q (input f)
    exact ⟨b,h⟩
  exact sufficient

theorem restricted : Vertical ↔ LLPO := ⟨necessary,fun h f => branch h (input f).fy⟩

#print axioms necessary
#print axioms exact_cost
#print axioms restricted
end CircleChoice
