import TurnSharp
set_option autoImplicit false
namespace TurnFlux.Cap
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex sq)
open TurnPair (det)
variable {P Q A B U V : Vertex} {x y z k a b : Int}

private theorem cancel (h : x+z≤y+z) : x≤y := by
  have f := orderJoin h (refl (-z))
  rw [asc,asc,inverse,Int.add_zero,Int.add_zero] at f
  exact f

private theorem quad (x : Int) : 3*x+x=4*x := by
  rw [show (4:Int)=3+1 from rfl,distributeLeft,Int.one_mul]

private theorem mulSq (x y : Int) : sq (x*y)=sq x*sq y := CircleChart.mix x y x y

private theorem sqmono (w : 0≤x) (l : x≤y) : sq x≤sq y := by
  exact tri (CircleChart.scale0 w l) (by rw [timesComm x y];exact CircleChart.scale0 (tri w l) l)


private theorem zero_neg (l : x≤0) : 0≤ -x := by
  have w := negOrder l
  rw [Int.neg_zero] at w
  exact w

private theorem boundSq (p : x≤a) (q : -x≤a) : sq x≤sq a := by
  by_cases t : 0<x
  · exact sqmono (weak t) p
  have w := sqmono (zero_neg (order t)) q
  unfold sq at w
  rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg] at w
  exact w

private theorem tiny (h : ¬good 2 P A) :
    2*det P.num A.num≤P.den*A.den ∧ -(2*det P.num A.num)≤P.den*A.den := by
  have r : ¬A.den*P.den≤2*det A.num P.num := fun t => h (.inr t)
  rw [timesComm A.den,reverse,timesNeg] at r
  exact ⟨order (fun e => h (.inl (weak e))),order (fun e => r (weak e))⟩

theorem strongDot (p : UnitVertex P) (q : UnitVertex Q) (h : ¬good 2 P Q) :
    3*sq (P.den*Q.den) ≤ sq (2*dot P Q) := by
  obtain ⟨u,v⟩ := tiny h
  have e := orderJoin (refl (sq (2*dot P Q))) (boundSq u v)
  rw [mulSq,mulSq,←distribute,norm_pair p q] at e
  apply cancel (z:=sq (P.den*Q.den))
  rw [quad,mulSq 2]
  exact e

private theorem high (p : 0<a) (h : 3*sq a≤sq (2*x)) : ¬4*x≤3*a ∨ ¬4*(-x)≤3*a := by
  by_cases g : 4*x ≤ 3*a
  · right
    intro t
    rw [timesNeg] at t
    have w := boundSq g t
    have l := scale (positive 3) h
    change (4:Int)*(3*sq a) ≤ sq 2*sq (2*x) at l
    rw [←slide,←mulSq,←slide] at l
    have y := tri l w
    rw [mulSq] at y
    have b := mulPos p p
    rw [timesComm,timesComm _ (sq a)] at y
    exact noLt (unscale b y) (show (9:Int)<12 from by decide)
  exact .inl g

private theorem mixed (p : 0<a) (q : 0<b) (x0 : 0≤x) (y0 : 0≤y)
    (hx : 3*sq a≤sq x) (hy : 3*sq b≤sq y) : 3*(a*b)≤x*y := by
  have sub {x y a b : Int} (p : 0<a) (x0 : 0≤x) (hx : 3*sq a≤sq x)
      (c : x*b≤y*a) (q : 0<b) : 3*(a*b)≤x*y := by
    have f := tri (rightScale q hx) (show sq x*b≤x*y*a by
      rw [sq,slide,slide];exact CircleChart.scale0 x0 c)
    apply unscale p
    simp only [timesComm,slide,switch,sq] at f ⊢
    exact f
  by_cases e : x*b≤y*a
  · exact sub p x0 hx e q
  rw [timesComm a,timesComm x]
  exact sub q y0 hy (order (fun t => e (weak t))) p

private theorem sym (P Q : Vertex) : dot P Q=dot Q P := by
  rw [dot,dot,timesComm P.num.1,timesComm P.num.2]

private theorem normal_det (P Q : Vertex) : det (normal P).num (normal Q).num=det P.num Q.num := by
  change P.num.2*(-Q.num.1)-(-P.num.1)*Q.num.2=P.num.1*Q.num.2-P.num.2*Q.num.1
  rw [timesNeg,timesComm (-_),timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm,timesComm Q.num.2]
  rfl

private theorem project (p : UnitVertex P) (Q U : Vertex) :
    det Q.num P.num*det U.num P.num =
    P.den*P.den*dot U Q-dot U P*dot P Q := by
  have r := plucker (normal P).num U.num (normal Q).num P.num
  rw [normal_dot,normal_dot,normal_dot,reverse (normal Q).num U.num,normal_dot,normal_det,
    reverse Q.num P.num,show dot P P=P.den*P.den from p,sym Q P,sym Q U,sym P U,
    timesNeg,timesComm (-_),timesNeg,timesComm _ (det Q.num P.num)] at r
  have h := congrArg Neg.neg r
  rw [Int.neg_neg,flipSum,Int.neg_neg,comm] at h
  exact h.symm

private theorem boundMul (hy : 0<y) (r : -x≤a) (s : a≤x)
    (f : b≤y) (g : -b≤y) : a*b≤x*y := by
  by_cases h : 0<a
  · exact tri (scale h f) (rightScale hy s)
  have w := negOrder (order h)
  have z := negOrder r
  rw [Int.neg_neg] at z
  rw [Int.neg_zero] at w
  have t := tri (CircleChart.scale0 w g) (rightScale hy z)
  rw [timesNeg,timesComm (-a),timesNeg,Int.neg_neg,timesComm] at t
  exact t


private theorem negMul (hy : 0<y) (r : a≤x) (s : -a≤x)
    (f : b≤y) (g : -b≤y) : -(a*b)≤x*y := by
  have h := negOrder s
  rw [Int.neg_neg] at h
  rw [←timesNeg]
  exact boundMul hy h r g (by rw [Int.neg_neg];exact f)

private theorem pull (p : UnitVertex P)
    (g : x*((U.den*P.den)*(Q.den*P.den)) ≤ (2*dot U P)*(2*dot Q P))
    (h : -(2*det U.num P.num*(2*det Q.num P.num)) ≤ y*((U.den*P.den)*(Q.den*P.den))) :
    x*(U.den*Q.den)≤4*dot U Q+y*(U.den*Q.den) := by
  rw [sym Q P,CircleChart.mix 2 (dot U P)] at g
  rw [CircleChart.mix,timesComm (det U.num P.num),project p,←timesNeg,diff] at h
  have e := orderJoin (refl ((2:Int)*2*(P.den*P.den*dot U Q))) h
  rw [←distribute,Int.sub_eq_add_neg,comm (dot U P*dot P Q),←asc,inverse,comm 0,Int.add_zero] at e
  have t := tri g e
  apply unscale (mulPos P.pos P.pos)
  rw [distribute]
  change x*((U.den*P.den)*(Q.den*P.den)) ≤ (4:Int)*(P.den*P.den*dot U Q)+_ at t
  simp only [slide,switch,timesComm] at t ⊢
  exact t

def Lift (P Q : Vertex) := P.den*Q.den ≤ 2*dot P Q

private theorem cap2 (p : UnitVertex P) (u : UnitVertex U) (q : UnitVertex Q)
    (a : ¬good 2 U P) (b : ¬good 2 Q P) (l : 0≤dot U P) (r : 0≤dot Q P) : Lift U Q := by
  have m := mixed (mulPos U.pos P.pos) (mulPos Q.pos P.pos)
    (CircleChart.scale0 (weak (positive 1)) l) (CircleChart.scale0 (weak (positive 1)) r)

  have g := m (strongDot u p a) (strongDot q p b)
  have h := negMul (mulPos Q.pos P.pos) (tiny a).1 (tiny a).2 (tiny b).1 (tiny b).2
  have t := pull (x:=3) (y:=1) p g (by rw [Int.one_mul];exact h)
  rw [show (3:Int)=2+1 from rfl,distributeLeft,Int.one_mul] at t
  have v := cancel t
  unfold Lift
  apply unscale (positive 1)
  rw [←slide _ 2]
  exact v


private theorem norm_det (p : UnitVertex P) (q : UnitVertex Q) :
    det P.num Q.num≤P.den*Q.den ∧ -(det P.num Q.num)≤P.den*Q.den := by
  have u := (RealTurn.bar_sample (RealTurn.fix p (positive 0))).1
  have g := CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit u q) true)
  rw [←TurnPair.bar_cross]
  have f := negOrder g.1
  rw [Int.neg_neg] at f
  exact ⟨g.2,f⟩

theorem acute (p : UnitVertex P) (u : UnitVertex U) (q : UnitVertex Q)
    (a : Lift U P) (b : Lift Q P) (h : ¬good 2 U Q) : 0<dot U Q := by
  have g := tri (rightScale (mulPos Q.pos P.pos) a) (scale (tri (mulPos U.pos P.pos) a) b)
  obtain ⟨i,j⟩ := norm_det u p
  obtain ⟨v,w⟩ := norm_det q p
  have z := scale (positive 3) (negMul (mulPos Q.pos P.pos) i j v w)
  have t := pull (x:=1) (y:=4) p (by rw [Int.one_mul];exact g) (by
    rw [CircleChart.mix 2 (det U.num P.num),←timesNeg]
    exact z)
  rw [Int.one_mul,show (4:Int)=3+1 from rfl,distributeLeft _ _ (U.den*Q.den),Int.one_mul,←asc] at t
  have e : 0≤4*dot U Q+3*(U.den*Q.den) := cancel (z:=U.den*Q.den) (by rw [comm 0,Int.add_zero];exact t)
  have f := orderJoin (refl (-(4*dot U Q))) e
  rw [Int.add_zero,←asc,comm (-_),inverse,comm 0,Int.add_zero,←timesNeg] at f
  rcases high (mulPos U.pos Q.pos) (strongDot u q h) with r|r
  · have g' : 0<4*dot U Q := by
      by_cases x : 0<4*dot U Q
      · exact x
      exact False.elim (r (tri (order x) (weak (mulPos (positive 2) (mulPos U.pos Q.pos)))))
    exact reflectPos (positive 3) g'
  exact False.elim (r f)

def Flip (A P : Vertex) := A=P ∨ A=antipode P
private theorem flipUnit (p : UnitVertex P) (h : Flip A P) : UnitVertex A := by
  rcases h with rfl|rfl
  · exact p
  exact antipode_unit p

private theorem flipHit (h : hit k A V) : hit k V (antipode A) := by
  have e : det V.num (antipode A).num=det A.num V.num := by
    dsimp only [det,antipode]
    rw [timesNeg,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm,timesComm V.num.2,timesComm V.num.1]
    rfl
  rw [hit,e]
  change V.den*A.den≤_
  rw [timesComm]
  exact h

private theorem both (P : Vertex) : antipode (antipode P)=P := by
  dsimp [antipode]
  rw [Int.neg_neg,Int.neg_neg]

private theorem swap (g : good k A B) : good k B A := g.elim Or.inr Or.inl

private theorem flipGood (h : Flip A P) (g : good k P Q) : good k A Q := by
  rcases h with rfl|rfl
  · exact g
  exact g.elim (fun t => .inr (flipHit t)) (fun t => .inl (antipode_hit t))

private theorem flipBack (h : Flip A P) : Flip P A := by
  rcases h with rfl|rfl
  · exact .inl rfl
  exact .inr (both P).symm

theorem unchanged (h : Flip A P) (f : Flip B Q) : good k A B ↔ good k P Q :=
  ⟨fun g => swap (flipGood (flipBack f) (swap (flipGood (flipBack h) g))),
   fun g => swap (flipGood f (swap (flipGood h g)))⟩

def align (U P : Vertex) := if 0≤dot P U then P else antipode P

private theorem flipped (U P : Vertex) : Flip (align U P) P := by
  unfold align
  split
  · exact .inl rfl
  exact .inr rfl

private theorem antiDot (P U : Vertex) : dot (antipode P) U = -dot P U := by
  dsimp [dot,antipode]
  rw [flipSum,timesComm (-_),timesComm (-_),timesNeg,timesNeg,timesComm U.num.1,timesComm U.num.2]

private theorem aligned (U P : Vertex) : 0≤dot (align U P) U := by
  unfold align
  split
  next g => exact g
  next g =>
    rw [antiDot]
    exact zero_neg (order (fun h => g (weak h)))

private theorem unique (h : Flip A P) (w : Lift A U) : align U P=A := by
  have y := reflectPos (positive 1) (tri (mulPos A.pos U.pos) w)
  rcases h with rfl|rfl
  · exact if_pos (weak y)
  rw [antiDot] at y
  exact if_neg (fun g => noLt (by rw [←Int.neg_zero]; exact negOrder g) y)

def SpanTwo (P Q : Vertex) :=
  ∃ A, UnitVertex A ∧ ¬good 2 P A ∧ ¬good 2 Q A

theorem lift_two (p : UnitVertex P) (u : UnitVertex U) (h : SpanTwo P U) :
    Lift (align U P) U := by
  obtain ⟨A,a,x,y⟩ := h
  have t := flipped U A
  have z := flipped (align U A) P
  have l := cap2 (flipUnit a t) (flipUnit p z) u
    (fun w => x ((unchanged z t).mp w))
    (fun w => y ((unchanged (show Flip U U from .inl rfl) t).mp w))
    (aligned _ _) (by rw [sym];exact aligned _ _)
  rw [unique z l]
  exact l
#print axioms strongDot
#print axioms lift_two
#print axioms acute

private theorem upgrade (hk : 2≤k) (v : ¬good k A B) : ¬good 2 A B :=
  fun g => v (g.elim (fun e => .inl (enlarge_hit (positive 1) hk e))
    (fun e => .inr (enlarge_hit (positive 1) hk e)))

theorem outside (p : UnitVertex P) (a : UnitVertex A)
    (x : 0≤det P.num A.num) (y : 0≤det P.num B.num)
    (r : 0<dot P B) (hk : 2≤k) (h : hit k A B) : hit k P B := by
  have v := plucker (normal P).num A.num P.num B.num
  rw [normal_dot,normal_dot,normal_dot,reverse P.num A.num,timesNeg,
    show dot P P=P.den*P.den from p] at v
  have z := negOrder (CircleChart.scale0 (weak r) x)
  rw [Int.mul_zero,Int.neg_zero] at z
  have t := orderJoin (refl (dot P A*det P.num B.num)) z
  rw [Int.add_zero,v] at t
  have g := (norm_det (normal_unit p) a).1
  rw [normal_dot] at g
  change dot P A ≤ P.den*A.den at g
  have i := CircleChart.scale0 y g
  rw [timesComm,timesComm (det P.num B.num)] at i
  have q := tri t i
  have m := tri (scale (mulPos P.pos P.pos) h) (by
    rw [switch (P.den*P.den)]
    exact scale (tri (positive 1) hk) q)
  unfold hit
  apply unscale (mulPos P.pos A.pos)
  simp only [timesComm,slide,switch] at m ⊢
  exact m

variable {n : Nat} {F : Nat → Vertex}

-- A family of arbitrary size. The only diameter requirement is the
-- existence of a two-weak-edge path to the common anchor for each entry.
theorem extreme (c : ∀ i, i≤n → UnitVertex (F i)) (u : UnitVertex U)
    (s : ∀ i, i≤n → SpanTwo (F i) U) (hk : 2≤k) :
    ∃ i, i≤n ∧ ∀ j, j≤n → ∀ l, l≤n →
      ¬good k (F i) (F j) → ¬good k (F i) (F l) → ¬good k (F j) (F l) := by
  let G := fun i => align U (F i)
  have f (i : Nat) : Flip (G i) (F i) := flipped _ _
  have g (i : Nat) (b : i≤n) : UnitVertex (G i) := flipUnit (c _ b) (f _)
  have w (i : Nat) (b : i≤n) : Lift (G i) U := lift_two (c _ b) u (s _ b)
  have t (i : Nat) (b : i≤n) : 0<det (normal U).num (G i).num := by
    rw [normal_dot,sym]
    exact reflectPos (positive 1) (tri (mulPos (G i).pos U.pos) (w _ b))
  let i := first G n
  have b : i≤n := first_le _ _
  have m := first_min (F:=G) t
  refine ⟨i,b,?_⟩
  intro j v l z h p q
  have a : ¬good k (G i) (G j) := fun e => h ((unchanged (f i) (f j)).mp e)
  have d : ¬good k (G i) (G l) := fun e => p ((unchanged (f i) (f l)).mp e)
  have y := acute u (g i b) (g j v) (w i b) (w j v) (upgrade hk a)
  have x := acute u (g i b) (g l z) (w i b) (w l z) (upgrade hk d)
  rcases (unchanged (f j) (f l)).mpr q with e|e
  · exact d (.inl (outside (g i b) (g j v) (m j v) (m l z) x hk e))
  exact a (.inl (outside (g i b) (g l z) (m l z) (m j v) y hk e))

#print axioms outside
#print axioms extreme

private theorem idle (A : Vertex) : ¬good 2 A A := by
  intro t
  have e : hit 2 A A := t.elim id id
  have v := hit_strict (positive 1) e
  rw [det,timesComm A.num.1,diag] at v
  exact noLt (refl _) v

private theorem one (u : UnitVertex U) (v : ¬good k A U) (hk : 2≤k) :
    SpanTwo A U := ⟨U,u,upgrade hk v,idle U⟩

private theorem two (u : UnitVertex B) (v : ¬good k A B) (w : ¬good k U B) (hk : 2≤k) :
    SpanTwo A U := ⟨B,u,upgrade hk v,upgrade hk w⟩

private theorem back (v : ¬good k A B) : ¬good k B A := fun g => v (swap g)

-- Two strong pairs must have at least one strong cross pair.
theorem noSquare (p : UnitVertex P) (q : UnitVertex Q) (a : UnitVertex A)
    (b : UnitVertex B) (hk : 2≤k) (e : good k P Q) (f : good k A B)
    (w : ¬good k P A) (x : ¬good k P B) (y : ¬good k Q A) (z : ¬good k Q B) :
    False := by
  let G := fun i => match i with
    | (0:Nat) => P
    | 1 => Q
    | 2 => A
    | _ => B
  have c (i : Nat) (u : i≤3) : UnitVertex (G i) ∧ SpanTwo (G i) P := by
    rcases up_to_3 u with rfl|rfl|rfl|rfl
    · exact ⟨p,P,p,idle P,idle P⟩
    · exact ⟨q,two a y w hk⟩
    · exact ⟨a,one p (back w) hk⟩
    exact ⟨b,one p (back x) hk⟩
  obtain ⟨i,v,g⟩ := extreme (F:=G) (fun i t => (c i t).1) p (fun i t => (c i t).2) hk
  rcases up_to_3 v with rfl|rfl|rfl|rfl
  · exact g 2 (by decide) 3 (by decide) w x f
  · exact g 2 (by decide) 3 (by decide) y z f
  · exact g 0 (by decide) 1 (by decide) (back w) (back y) e
  exact g 0 (by decide) 1 (by decide) (back x) (back z) e

theorem noPentagon (p : UnitVertex P) (q : UnitVertex Q) (a : UnitVertex A)
    (b : UnitVertex B) (u : UnitVertex U) (hk : 2≤k)
    (h : good k P Q) (i : good k Q A) (j : good k A B) (l : good k B U) (m : good k U P)
    (v : ¬good k P A) (w : ¬good k Q B) (x : ¬good k A U) (y : ¬good k B P) (z : ¬good k U Q) :
    False := by
  let G := fun i => match i with
    | (0:Nat) => P
    | 1 => Q
    | 2 => A
    | 3 => B
    | _ => U
  have c (r : Nat) (s : r≤4) : UnitVertex (G r) ∧ SpanTwo (G r) P := by
    rcases Nat.eq_or_lt_of_le s with rfl|t
    · exact ⟨u,two a (back x) v hk⟩
    rcases up_to_3 (Nat.le_of_lt_succ t) with rfl|rfl|rfl|rfl
    · exact ⟨p,P,p,idle P,idle P⟩
    · exact ⟨q,two b w (back y) hk⟩
    · exact ⟨a,one p (back v) hk⟩
    exact ⟨b,one p y hk⟩
  obtain ⟨r,e,g⟩ := extreme (F:=G) (fun i t => (c i t).1) p (fun i t => (c i t).2) hk
  rcases Nat.eq_or_lt_of_le e with rfl|t
  · exact g 1 (by decide) 2 (by decide) z (back x) i
  rcases up_to_3 (Nat.le_of_lt_succ t) with rfl|rfl|rfl|rfl
  · exact g 2 (by decide) 3 (by decide) v (back y) j
  · exact g 3 (by decide) 4 (by decide) w (back z) l
  · exact g 4 (by decide) 0 (by decide) x (back v) m
  exact g 0 (by decide) 1 (by decide) y (back w) h

#print axioms noSquare
#print axioms noPentagon
end TurnFlux.Cap
