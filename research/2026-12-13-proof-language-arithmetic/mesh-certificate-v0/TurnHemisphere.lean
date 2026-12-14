import TurnCartesian
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}
open CutHost (Point less)
open CircleSigned (Snap)
open ModulusZone (Value)
open RelationalTail (Sep)
variable {X Y : Point} {r : Value}

def stock (k : Int) := 2*k+1
def effort (k : Int) := stock k*stock k + 1
theorem effort_pos (k : Int) : 0<effort k := orderJoin (CircleChart.nn (stock k)) (refl 1)
def twist (k : Int) := RealTurn.bar (TurnPair.read (stock k,1) (effort_pos k))
def ahead (k : Int) (P : Vertex) := product (twist k) P

theorem twist_unit (k : Int) : UnitVertex (twist k) :=
  (RealTurn.bar_sample (RealTurn.fix (TurnPair.unit (p:=(stock k,1)) (effort_pos k)) (positive 0))).1

private theorem dbl (x : Int) : 2*x=x+x := by
  rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]

private theorem twist_num (k : Int) :
    (twist k).num=(stock k*stock k-1,-(2*stock k)) := by
  dsimp only [twist,RealTurn.bar,TurnPair.bar,TurnPair.read,TurnPair.compose]
  rw [timesComm (stock k) 1,Int.one_mul,Int.one_mul,dbl]

private theorem expand (x y : Int) (P Q : Raw) :
    det (TurnPair.compose (x,-y) P) Q =
      x*det P Q + y*(P.1*Q.1+P.2*Q.2) := by
  dsimp only [det,TurnPair.compose]
  rw [timesComm (-y),timesNeg,timesComm P.2 y,timesComm (-y),timesNeg,timesComm P.1 y,
      Int.sub_eq_add_neg (a:=x*P.1),Int.neg_neg,distributeLeft,distributeLeft,
      timesComm (-_),timesNeg,timesComm Q.1 (y*_),Int.sub_eq_add_neg,flipSum,Int.neg_neg,
      shuffle,timesSub,distribute,comm (y*(P.1*Q.1))]
  simp only [slide]
  rfl

theorem rotated (k : Int) (P Q : Vertex) :
    det (ahead k P).num Q.num=
    (stock k*stock k-1)*det P.num Q.num+2*stock k*dot P Q := by
  change det (TurnPair.compose (twist k).num P.num) _ = _
  rw [twist_num,expand]
  rfl

private theorem split (k : Int) :
    stock k*stock k-1=2*stock k*k+2*k := by
  unfold stock
  rw [distributeLeft,Int.one_mul,Int.sub_eq_add_neg,asc,asc,inverse,Int.add_zero]
  rw [timesComm (2*k),slide 2, switch (2*k+1) 2]

private theorem positive_stock (hk : 0<k) : 0<stock k :=
  orderJoin (weak (mulPos (positive 1) hk)) (refl _)

private theorem dot_floor (p : UnitVertex P) (q : UnitVertex Q) :
    -(P.den*Q.den)≤dot P Q := by
  have w := (RealTurn.bar_sample (RealTurn.fix p (positive 0))).1
  have z := (CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit w q) false)).1
  change -(P.den*Q.den)≤P.num.1*Q.num.1-(-P.num.2)*Q.num.2 at z
  rw [timesComm (-_),timesNeg,Int.sub_eq_add_neg,Int.neg_neg,timesComm Q.num.2] at z
  exact z

private theorem from_det (k : Int) (P Q : Vertex)
    (h : P.den*Q.den≤det (ahead k P).num Q.num) :
    hit (effort k) (ahead k P) Q := by
  change effort k*P.den*Q.den≤_
  rw [slide]
  exact scale (effort_pos k) h

theorem close_first (p : UnitVertex P) (hk : 0<k) : hit (effort k) (ahead k P) P := by
  apply from_det
  have z : det P.num P.num=0 := by rw [det,timesComm P.num.2,diag]
  rw [rotated,z,Int.mul_zero,comm 0,Int.add_zero]
  have w : dot P P=P.den*P.den := p
  rw [w]
  exact enough (mulPos P.pos P.pos) (mulPos (positive 1) (positive_stock hk))

theorem close_second (p : UnitVertex P) (q : UnitVertex Q) (hk : 0<k) (h : hit k P Q) :
    hit (effort k) (ahead k P) Q := by
  apply from_det
  rw [rotated,split,distributeLeft,slide (2*stock k)]
  have a := scale (mulPos (positive 1) (positive_stock hk)) h
  have b := scale (mulPos (positive 1) (positive_stock hk)) (dot_floor p q)
  rw [timesNeg] at b
  have z := orderJoin a b
  rw [inverse] at z
  have w := enlarge_hit hk (enough hk (positive 1)) h
  have v := orderJoin w z
  rw [Int.add_zero,←asc] at v
  rw [comm (2*stock k*(k*_))]
  exact v

def choose (k : Int) (P Q : Vertex) :=
  if P.den*Q.den ≤ 2*dot P Q then normal P
  else if 0<det P.num Q.num then ahead (2*k) P else ahead (2*k) Q

theorem choose_unit (k : Int) (p : UnitVertex P) (q : UnitVertex Q) :
    UnitVertex (choose k P Q) := by
  unfold choose
  split
  · exact normal_unit p
  split
  · exact RealTurn.unit (twist_unit _) p
  exact RealTurn.unit (twist_unit _) q

theorem leverage (hk : 0<k) : k≤effort k := by
  have a := enough hk (positive 1)
  have t := positive_stock hk
  have f := orderJoin (refl (2*k)) (weak (positive 0))
  rw [Int.add_zero] at f
  have g := orderJoin (enough t t) (weak (positive 0))
  rw [Int.add_zero] at g
  exact tri a (tri f g)

theorem gains (p : UnitVertex P) (q : UnitVertex Q) (hk : 0<k) (h : Far k P Q) :
    hit (effort (2*k)) (choose k P Q) P ∧ hit (effort (2*k)) (choose k P Q) Q := by
  have w := mulPos (positive 1) hk
  unfold choose
  split
  next e =>
    have t := scale (positive 1) (show 1≤k from hk)
    rw [timesComm _ 1,Int.one_mul] at t
    have v := tri t (leverage w)
    refine ⟨enlarge_hit (positive 1) v (normal_self p),enlarge_hit (positive 1) v ?_⟩
    rw [hit,normal_dot];exact e
  next e =>
    have g := (polar p q hk h).resolve_left e
    split
    next a =>
      have d : hit (2*k) P Q := by
        rcases g with z|z
        · exact z
        have r := reflectPos w (tri (mulPos Q.pos P.pos) z)
        rw [reverse] at r
        have u := negOrder (weak a)
        rw [Int.neg_zero] at u
        exact False.elim (noLt u r)
      exact ⟨close_first p w,close_second p q w d⟩
    next a =>
      have d := g.resolve_left (fun z => a (reflectPos w (tri (mulPos P.pos Q.pos) z)))
      exact ⟨close_second q p w d,close_first q w⟩

theorem certify (hk : 0<k) (p : Sample (precision (effort (2*k))) S P)
    (q : Sample (precision (effort (2*k))) T Q) (h : Far k P Q) :
    Positive (embed (choose k P Q)) S ∧ Positive (embed (choose k P Q)) T := by
  obtain ⟨f,g⟩ := gains p.1 q.1 hk h
  have l := effort_pos (2*k)
  have w := RealTurn.fix (choose_unit k p.1 q.1) (ChartOrder.prec l)
  exact ⟨realize l w p f,realize l w q g⟩

def Encloses (S T : Site) :=
  ∃ k : Int, 0<k ∧ ∃ P Q, Sample (precision (effort (2*k))) S P ∧
    Sample (precision (effort (2*k))) T Q ∧ Far k P Q

private theorem separated_coord (e : less X Y ∨ less Y X) :
    ∃ k : Int, 0<k ∧ ∀ x y, Snap k X x → Snap k Y y → Wide k x y := by
  rcases e with h|h
  · obtain ⟨k,p,f⟩ := ChartOrder.apart h
    exact ⟨k,p,fun x y a b => .inl (f x y a b)⟩
  obtain ⟨k,p,f⟩ := ChartOrder.apart h
  exact ⟨k,p,fun x y a b => .inr (f y x b a)⟩

theorem resolve (e : Apart (opposite S) T) :
    ∃ k : Int, 0<k ∧ ∀ P Q, Sample (precision (effort (2*k))) S P →
      Sample (precision (effort (2*k))) T Q → Far k P Q := by
  have w : ∃ i : Bool, less (component (opposite S) i) (component T i) ∨
      less (component T i) (component (opposite S) i) := by
    rcases e with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨i,h⟩ := w
  obtain ⟨k,p,r⟩ := separated_coord h
  refine ⟨k,p,?_⟩
  intro P Q a b
  have g := mulPos (positive 1) p
  exact radius i (r _ _ (lower (opposite_sample (trimSample g (leverage g) a)) p i)
    (lower (trimSample g (leverage g) b) p i))

theorem enclose (s : Circle S) (t : Circle T) (e : Apart (opposite S) T) : Encloses S T := by
  obtain ⟨k,h,z⟩ := resolve e
  have g := ChartOrder.prec (effort_pos (2*k))
  obtain ⟨P,a⟩ := RealTurn.dense s _ g
  obtain ⟨Q,b⟩ := RealTurn.dense t _ g
  exact ⟨k,h,P,Q,a,b,z _ _ a b⟩

def Hemisphere (S T : Site) := ∃ U, UnitVertex U ∧ Positive (embed U) S ∧ Positive (embed U) T

theorem locate (h : Encloses S T) : Hemisphere S T := by
  obtain ⟨k,l,P,Q,p,q,z⟩ := h
  exact ⟨_,choose_unit _ p.1 q.1,certify l p q z⟩

theorem open_half (s : Circle S) (t : Circle T) : Short S T ↔ Hemisphere S T := by
  constructor
  · exact fun h => locate (enclose s t (required s h))
  rintro ⟨_,a,b,c⟩
  exact .inr ⟨_,true,RealTurn.embedded a,b,c⟩

theorem plane (s : Circle S) (t : Circle T) : Hemisphere S T ↔ Apart (opposite S) T :=
  (open_half s t).symm.trans (cartesian s t)

/-- Integer-stock finite receipt. The name-level interpretation separately
requires genuine samples at precision 16*((4*k+1)^2+1). -/
def probe (k : Int) (P Q : Vertex) : Option Vertex :=
  if 0<k then
    if sq (P.den*Q.den) ≤ sq k*(sq (dx P Q)+sq (dy P Q)) then some (choose k P Q) else none
  else none

theorem probe_ok (p : Sample (precision (effort (2*k))) S P)
    (q : Sample (precision (effort (2*k))) T Q) (h : probe k P Q=some U) :
    UnitVertex U ∧ Positive (embed U) S ∧ Positive (embed U) T := by
  unfold probe at h
  split at h
  next hk =>
    split at h
    next f =>
      cases h
      exact ⟨choose_unit k p.1 q.1,certify hk p q f⟩
    contradiction
  contradiction

theorem probe_iff (s : Circle S) (t : Circle T) :
    Short S T ↔ ∃ k P Q U, Sample (precision (effort (2*k))) S P ∧
      Sample (precision (effort (2*k))) T Q ∧ probe k P Q=some U := by
  constructor
  · intro h
    obtain ⟨k,hk,P,Q,p,q,r⟩ := enclose s t (required s h)
    exact ⟨k,P,Q,choose k P Q,p,q,by unfold Far at r; rw [probe,if_pos hk,if_pos r]⟩
  rintro ⟨_,_,_,_,p,q,h⟩
  exact (open_half s t).mpr ⟨_,probe_ok p q h⟩

private def demo (k : Int) (A : Vertex) :=
  (probe k RealTurn.one A).map (fun u => (u.num,u.den))
#eval (demo 1 RealTurn.one, demo 1 ⟨(0,1),1,positive 0⟩,
       demo 2 ⟨(-4,3),5,positive 4⟩, demo 20 (antipode RealTurn.one))

#print axioms probe_ok
#print axioms probe_iff
#print axioms twist_unit
#print axioms rotated
#print axioms close_first
#print axioms close_second
#print axioms choose_unit
#print axioms gains
#print axioms certify
#print axioms resolve
#print axioms enclose
#print axioms locate
#print axioms open_half
#print axioms plane
end TurnFlux
