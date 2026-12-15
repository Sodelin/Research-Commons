import DirectedOptionalLayers
import VanishingTagEdits
set_option autoImplicit false
namespace OptionalTailBudget
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom Near)
open RelationalTail (Sep)
open OptionalLayers (Layer)
open DirectedOptionalLayers (stage union)
open VisibleConservative (support)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open Spike.Stack (assoc symV)
variable {G : Graph} {a b x y z l u : Value}

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]


private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [symV x r,symV y r]
  exact monotone r h




private theorem negAdd (u v : Value) : neg (add u v)=add (neg u) (neg v) := by
  have ext {x y : Value} (v : x.v=y.v) (d : x.d=y.d) : x=y := by
    cases x;cases y;dsimp only at v d;cases v;cases d;rfl
  apply @ext (neg (add u v)) (add (neg u) (neg v)) _ rfl
  dsimp only [OrientedCut.neg,add,AdjacentSplice.plus]
  rw [flipSum,timesComm (-u.v),timesComm (-v.v),timesNeg,timesNeg,timesComm v.d u.v,timesComm u.d v.v]


private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  have one (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [zeroTimes,Int.add_zero,one,one]

def AbsAtMost (w v : Value) := le v w ∧ le (neg v) w

theorem abs_add (p : AbsAtMost x y) (q : AbsAtMost z u) :
    AbsAtMost (add x z) (add y u) := by
  refine ⟨both p.1 q.1,?_⟩
  rw [negAdd]
  exact both p.2 q.2

theorem near_zero {j : Int} (hj : 0<j) (p : AbsAtMost x y) (q : ¬Sep j (atom 0) x) :
    Near j y (atom 0) := by
  constructor
  · intro h
    exact q (CutMesh.right hj p.2 (OrientedCut.reflected.mpr h))
  exact fun h=>q (CutMesh.right hj p.1 h)

theorem support_exact (ds : Nat → Layer) (n : Nat) (t : Value) :
    support (stage G ds n) t ↔ support G t := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (OptionalLayers.support_translate (ds n).zero t).trans ih

def budget (w : Nat → Value) (n : Nat) : Nat → Value
  | 0 => atom 0
  | m+1 => add (budget w n m) (w (n+m))

def LocalCap (G : Graph) (ds : Nat → Layer) (w : Nat → Value) (a b : Value) :=
  ∀ i t v, le a t → le t b → support G t → (ds i).defect t v → AbsAtMost (w i) v

theorem rollback {ds : Nat → Layer} {w : Nat → Value} (h : LocalCap G ds w a b)
    (n m : Nat) {t v : Value} (at' : le a t) (tb : le t b)
    (e : stage G ds (n+m) t v) :
    ∃ y r, stage G ds n t y ∧ Same v (add y r) ∧ AbsAtMost (budget w n m) r := by
  induction m generalizing v with
  | zero => exact ⟨v,atom 0,e,(neutral _).symm,refl _,refl _⟩
  | succ m ih =>
    obtain ⟨p,d,hp,hd,q⟩ := e
    obtain ⟨y,r,hy,er,br⟩ := ih hp
    have gx := (support_exact ds (n+m) t).mp ⟨p,hp⟩
    have bd := h (n+m) t d at' tb gx hd
    refine ⟨y,add r d,hy,?_ ,abs_add br bd⟩
    rw [←assoc]
    exact same_trans q (GaugeReplay.carryAdd er rfl)

def TailSmall (w : Nat → Value) :=
  ∀ j : Int, 0<j → ∃ n,∀ m, ¬Sep j (atom 0) (budget w n m)

theorem retag (w : Nat → Value) (ds : Nat → Layer) (h : LocalCap G ds w a b) {j : Int}
    (hj : 0<j) (n : Nat) (small : ∀ m, ¬Sep j (atom 0) (budget w n m)) :
    VanishingTagEdits.Retag j (stage G ds n) (union G ds) a b := by
  rintro t v ax xb ⟨i,e⟩
  cases Nat.le_total i n with
  | inl p => exact ⟨v,DirectedOptionalLayers.monotone _ p _ _ e,CanonicalSecant.same_near hj rfl⟩
  | inr p =>
    have e' : stage G ds (n+(i-n)) t v := (cut p).symm ▸ e
    obtain ⟨y,r,g,f,b⟩ := rollback h n (i-n) ax xb e'
    have q := near_zero hj b (small (i-n))
    refine ⟨y,g,?_⟩
    have u := q.1
    have v := q.2
    have l (i : Sep j (add y r) (add y (atom 0))) : False := by
      rw [symV y r,symV y (atom 0)] at i
      exact u ((FamilyFTC.shiftSep _ _ _ _).mp i)
    have k (i : Sep j (add y (atom 0)) (add y r)) : False := by
      rw [symV y r,symV y (atom 0)] at i
      exact v ((FamilyFTC.shiftSep _ _ _ _).mp i)
    exact ⟨fun d=>l (GaugeReplay.carrySep f (neutral y).symm d),
      fun d=>k (GaugeReplay.carrySep (neutral y).symm f d)⟩

theorem sufficient (w : Nat → Value) (ds : Nat → Layer) (g : Integrates G a b)
    (h : LocalCap G ds w a b) (small : TailSmall w)
    (prefix_good : ∀ n, Integrates (stage G ds n) a b) :
    Integrates (union G ds) a b ∧ SameTests G (union G ds) a b := by
  apply VanishingTagEdits.limit g (fun _ _ h=>⟨0,h⟩)
  intro j hj
  obtain ⟨n,f⟩ := small j hj
  have preserve (n : Nat) : SameTests G (stage G ds n) a b := by
    induction n with
    | zero => exact fun _=>⟨Iff.rfl,Iff.rfl⟩
    | succ n ih =>
      intro p
      have r := VisibleConservative.conservation (ds n).zero (prefix_good n)
        (prefix_good (n+1)) p
      exact ⟨(ih p).1.trans r.1,(ih p).2.trans r.2⟩
  exact ⟨_,prefix_good n,preserve n,retag w ds h hj n f⟩

#print axioms abs_add
#print axioms support_exact
#print axioms rollback
#print axioms retag
#print axioms sufficient

theorem budget_le {w r : Nat → Value}
    (h : ∀ i, le (add (w i) (r (i+1))) (r i)) (n m : Nat) :
    le (add (budget w n m) (r (n+m))) (r n) := by
  induction m with
  | zero =>
    change le (add (atom 0) (r n)) (r n)
    rw [symV]
    exact GaugeReplay.carryLe (neutral _).symm rfl (refl _)
  | succ m ih =>
    change le (add (add (budget w n m) (w (n+m))) (r ((n+m)+1))) (r n)
    rw [assoc]
    exact trans (monotone _ (h _)) ih

theorem tail_by_reserve {w r : Nat → Value}
    (h : ∀ i, le (add (w i) (r (i+1))) (r i))
    (nonneg : ∀ i, le (atom 0) (r i))
    (small : ∀ j : Int, 0<j → ∃ n, ¬Sep j (atom 0) (r n)) :
    TailSmall w := by
  intro j hj
  obtain ⟨n,q⟩ := small j hj
  refine ⟨n,fun m e=>?_⟩
  have p := GaugeReplay.carryLe (neutral _ ) rfl (monotone (budget w n m) (nonneg (n+m)))
  exact q (CutMesh.right hj (trans p (budget_le h n m)) e)

theorem sufficient_by_reserve (w r : Nat → Value) (ds : Nat → Layer) (g : Integrates G a b)
    (h : LocalCap G ds w a b)
    (res : ∀ i, le (add (w i) (r (i+1))) (r i))
    (nonneg : ∀ i, le (atom 0) (r i))
    (small : ∀ j : Int, 0<j → ∃ n, ¬Sep j (atom 0) (r n))
    (prefix_good : ∀ n, Integrates (stage G ds n) a b) :
    Integrates (union G ds) a b ∧ SameTests G (union G ds) a b :=
  sufficient w ds g h (tail_by_reserve res nonneg small) prefix_good

#print axioms budget_le
#print axioms tail_by_reserve
#print axioms sufficient_by_reserve
end OptionalTailBudget
