import GaugeReplay
set_option autoImplicit false
namespace GaugeReplay
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (area le)
open CutAudit (lt)
open RelationalTail (Sep Family Late Supply)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open ReverseLocal (atPoint)

variable {a b c x y z p q l u : Value} {k : Int} {P : Value → Family} {s t : Tree}

-- No common scale, divisibility or canonical representative required.
private theorem cross (h : Same x a) (y b : Value) :
    x.v*y.d*(a.d*b.d) = a.v*b.d*(x.d*y.d) := by
  calc
    _ = x.v*a.d*(y.d*b.d) := by rw [slide,switch y.d a.d,←slide]
    _ = a.v*x.d*(y.d*b.d) := by rw [show x.v*a.d = a.v*x.d from h]
    _ = _ := by apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

private theorem cross' (h : Same y b) (x a : Value) :
    y.v*x.d*(a.d*b.d) = b.v*a.d*(x.d*y.d) := by
  rw [timesComm a.d b.d,timesComm x.d y.d]
  exact cross h x a

theorem carryAdd (h : Same x a) (g : Same y b) : Same (add x y) (add a b) := by
  dsimp only [Same,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,cross h y b,cross' g x a]

private theorem diffCross (h : Same x a) (g : Same y b) :
    (y.v*x.d-x.v*y.d)*(a.d*b.d)=(b.v*a.d-a.v*b.d)*(x.d*y.d) := by
  rw [subTimes,subTimes,cross h y b,cross' g x a]

theorem carryArea (h : Same x a) (g : Same y b) (f : Same z c) :
    Same (area x y z) (area a b c) := by
  dsimp only [Same,area,AdjacentSplice.delta]
  rw [timesComm b.d a.d,timesComm y.d x.d,slide,switch z.v,←slide,diffCross h g,
      show z.v*c.d=c.v*z.d from f]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

theorem carryLe (h : Same x a) (g : Same y b) (e : le x y) : le a b := by
  have m := rightScale (mulPos a.pos b.pos) e
  rw [cross h y b,cross' g x a,timesComm _ (x.d*y.d),timesComm _ (x.d*y.d)] at m
  exact unscale (mulPos x.pos y.pos) m

theorem carryLt (h : Same x a) (g : Same y b) (e : lt x y) : lt a b := by
  have m := ltScale (mulPos a.pos b.pos) e
  rw [timesComm (a.d*b.d),timesComm (a.d*b.d),cross h y b,cross' g x a,
    timesComm _ (x.d*y.d),timesComm _ (x.d*y.d)] at m
  exact ltUnscale (mulPos x.pos y.pos) m

theorem carrySep (h : Same x a) (g : Same y b) (e : Sep k x y) : Sep k a b := by
  have m := rightScale (mulPos a.pos b.pos) e
  rw [slide k,diffCross h g,←slide k,timesComm (k*_)] at m
  exact unscale (mulPos x.pos y.pos) m

inductive Recode : Tree → Tree → Prop where
  | cell {x y z a b c : Value} : Same x a → Same y b → Same z c →
      Recode (.cell x y z) (.cell a b c)
  | fork {x a : Value} {s t u v : Tree} : Same x a → Recode s t → Recode u v →
      Recode (.fork x s u) (.fork a t v)

def Equivalent (r w : Result) :=
  Same r.low w.low ∧ Same r.high w.high ∧ Same r.score w.score

theorem evaluate (r : Recode s t) (h : Same x a) (g : Same y b) :
    Equivalent (run s x y) (run t a b) := by
  induction r generalizing x y a b with
  | cell l u v => exact ⟨carryArea h g l,carryArea h g u,carryArea h g v⟩
  | fork e _ _ ih jh =>
    obtain ⟨l,u,v⟩ := ih h e
    obtain ⟨l',u',v'⟩ := jh e g
    exact ⟨carryAdd l l',carryAdd u u',carryAdd v v'⟩

private theorem move {n : Nat} (h : Same x a) (d : Late (atPoint P x) n z) :
    Late (atPoint P a) n z := by
  obtain ⟨j,m,v,f,e⟩ := d
  exact ⟨j,m,v,same_trans f h,e⟩

theorem transfer (r : Recode s t) (h : Same x a) (g : Same y b) (d : Valid P s x y) :
    Valid P t a b := by
  induction r generalizing x y a b with
  | cell l u v =>
    intro k hk
    obtain ⟨n,f⟩ := d k hk
    refine ⟨n,?_⟩
    intro i j hi hj
    obtain ⟨lo,up⟩ := f i j (move h.symm hi) (move g.symm hj)
    exact ⟨fun e => lo (carrySep rfl (carryAdd (carryArea h g l).symm rfl) e),
      fun e => up (carrySep (carryAdd (carryArea h g u).symm rfl) rfl e)⟩
  | fork e _ _ ih jh =>
    obtain ⟨w,f,f'⟩ := d
    refine ⟨?_,ih h e f,jh e g f'⟩
    intro n
    obtain ⟨v,wv⟩ := w n
    exact ⟨v,move e wv⟩

private theorem bool_eq {x y : Bool} (h : x=true ↔ y=true) : x=y := by
  cases x <;> cases y
  · rfl
  · exact h.mpr rfl
  · exact (h.mp rfl).symm
  · rfl

theorem same_check {r w : Result} (h : Equivalent r w) : check k r = check k w := by
  obtain ⟨l,u,v⟩ := h
  apply bool_eq
  apply (check_iff _).trans
  apply Iff.trans _ (check_iff _).symm
  exact ⟨fun ⟨p,x,y,z⟩ => ⟨p,carryLe l v x,carryLe v u y,fun e => z (carrySep l.symm u.symm e)⟩,
    fun ⟨p,x,y,z⟩ => ⟨p,carryLe l.symm v.symm x,carryLe v.symm u.symm y,fun e => z (carrySep l u e)⟩⟩

theorem same_accept {r w : Result} (h : Equivalent r w) (lo : Same p l) (hi : Same q u) :
    accept k p q r = accept k l u w := by
  apply bool_eq
  apply (accept_iff _ _ _).trans
  apply Iff.trans _ (accept_iff _ _ _).symm
  rw [same_check h]
  exact ⟨fun ⟨d,e,f⟩ => ⟨d,carryLt lo h.1 e,carryLt h.2.1 hi f⟩,
    fun ⟨d,e,f⟩ => ⟨d,carryLt lo.symm h.1.symm e,carryLt h.2.1.symm hi.symm f⟩⟩

theorem flip (r : Recode s t) : Recode t s := by
  induction r with
  | cell l u v => exact .cell l.symm u.symm v.symm
  | fork e _ _ ih jh => exact .fork e.symm ih jh

/-- Arbitrary independent encodings, including seams and threshold requests.
    The input graph need not be invariant: atPoint saturates precisely the abscissa. -/
theorem replay (r : Recode s t) (h : Same x a) (g : Same y b) (lo : Same p l) (hi : Same q u) :
    (Valid P s x y ↔ Valid P t a b) ∧ Same (run s x y).score (run t a b).score ∧
    check k (run s x y) = check k (run t a b) ∧
    accept k p q (run s x y) = accept k l u (run t a b) :=
  let e := evaluate r h g
  ⟨⟨transfer r h g,transfer (flip r) h.symm g.symm⟩,e.2.2,same_check e,same_accept e lo hi⟩

#print axioms carryAdd
#print axioms carryArea
#print axioms carryLe
#print axioms carryLt
#print axioms carrySep
#print axioms evaluate
#print axioms transfer
#print axioms same_check
#print axioms same_accept
#print axioms flip
#print axioms replay
end GaugeReplay
