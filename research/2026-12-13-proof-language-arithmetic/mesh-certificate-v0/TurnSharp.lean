import TurnPanel
import TurnPatch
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
variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}


variable {O : Vertex} {R : Site} {b c : Nat}

variable {j l d : Nat}

namespace Sharp
variable {b : Int}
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

def perp (A : Vertex) : Raw := (A.num.2,-A.num.1)

private theorem perpId (a : UnitVertex A) : det (perp A) A.num=A.den*A.den := by
  dsimp only [perp,det]
  rw [timesComm (-_),timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact a

private theorem perpUnit (a : UnitVertex A) :
    UnitVertex ⟨perp A,A.den,A.pos⟩ := by
  change A.num.2*A.num.2+(-A.num.1)*(-A.num.1)=_
  rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg,comm]
  exact a

private theorem dotBound (a : UnitVertex A) (p : UnitVertex P) :
    -(A.den*P.den)≤det (perp A) P.num ∧ det (perp A) P.num≤A.den*P.den := by
  have u := (RealTurn.bar_sample (RealTurn.fix (perpUnit a) (positive 0))).1
  have f := CircleSigned.valid_iff.mp (RealTurn.valid (RealTurn.unit u p) true)
  rw [←TurnPair.bar_cross]
  exact f

private theorem tiny (h : ¬good k P A) :
    k*det P.num A.num≤P.den*A.den ∧ -(k*det P.num A.num)≤P.den*A.den := by
  have r : ¬A.den*P.den≤k*det A.num P.num := fun t => h (.inr t)
  rw [timesComm A.den,reverse,timesNeg] at r
  exact ⟨order (fun e => h (.inl (weak e))),order (fun e => r (weak e))⟩


private theorem ltFail (h : ¬y≤x) : x<y := by
  by_cases e : x<y
  · exact e
  exact False.elim (h (order e))

private theorem strictBound (hx : 0<x) (r : -x≤a) (s : a≤x)
    (f : b<y) (g : -b<y) : a*b<x*y := by
  by_cases hb : 0<b
  · exact weakStrict (rightScale hb s) (ltScale hx f)
  have t := negOrder (order hb)
  rw [Int.neg_zero] at t
  have z := negOrder r
  rw [Int.neg_neg] at z
  have m := CircleChart.scale0 t z
  rw [timesNeg,timesComm (-b),timesNeg,timesComm (-b),timesNeg,Int.neg_neg] at m
  rw [←timesNeg] at m; exact weakStrict m (ltScale hx g)

theorem separated (p : UnitVertex P) (q : UnitVertex Q) (a : UnitVertex A)
    (e : P.den*Q.den+P.den*Q.den ≤ k*det P.num Q.num) : good k P A ∨ good k Q A := by
  by_cases hp : P.den*A.den≤k*det P.num A.num
  · exact .inl (.inl hp)
  by_cases hp' : A.den*P.den≤k*det A.num P.num
  · exact .inl (.inr hp')
  by_cases hq : Q.den*A.den≤k*det Q.num A.num
  · exact .inr (.inl hq)
  by_cases hq' : A.den*Q.den≤k*det A.num Q.num
  · exact .inr (.inr hq')
  rw [timesComm A.den,reverse,timesNeg] at hp'
  obtain ⟨j,l⟩ := tiny (k:=k) (P:=Q) (A:=A) (fun u => u.elim hq hq')
  have v := dotBound a p
  have w := dotBound a q
  have u := boundMul (mulPos Q.pos A.pos) v.1 v.2 l
    (show - -(k*det Q.num A.num)≤Q.den*A.den by rw [Int.neg_neg];exact j)
  have r := strictBound (mulPos A.pos Q.pos) w.1 w.2 (ltFail hp) (ltFail hp')
  rw [←timesNeg,←reverse,switch _ k] at u
  rw [switch _ k] at r
  have b := orderJoin u (show _+1 ≤ _ from r)
  rw [← asc] at b
  rw [←distribute,plucker,perpId a] at b
  have c := mulPos A.pos A.pos
  have h : (A.den*P.den)*(Q.den*A.den)+(A.den*Q.den)*(P.den*A.den) ≤
      A.den*A.den*(P.den*Q.den+P.den*Q.den) := by
    rw [distribute]
    simp only [timesComm,slide,switch]
    exact refl _
  rw [switch k] at b
  exact False.elim (noLt (tri h (scale c e)) b)


private theorem stockGap (h : hit k Q P) :
    Q.den*P.den+Q.den*P.den ≤ 2*k*det Q.num P.num := by
  rw [slide,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  exact orderJoin h h

private theorem widen (hk : 0<k) (e : hit k A B) : hit (2*k) A B :=
  enlarge_hit hk (enough hk (positive 1)) e

-- An edge-counted path from one index to another. The ambient bound n is inclusive.
inductive HardPath (n : Nat) (k : Int) (F : Nat → Vertex) : Nat → Nat → Nat → Prop where
  | nil {i} : i≤n → HardPath n k F 0 i i
  | cons {i j l d} : i≤n → hit k (F i) (F j) → HardPath n k F d j l → HardPath n k F (Nat.succ d) i l

private theorem tightHops (h : IncomingHit n k F) (m : Nat) :
    ∃ f : Nat → Nat, (∀ i, i≤m → f i≤n) ∧
      ∀ i, i<m → hit k (F (f (i+1))) (F (f i)) := by
  induction m with
  | zero => exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,fun i e => False.elim (Nat.not_lt_zero i e)⟩
  | succ m ih =>
    obtain ⟨f,p,q⟩ := ih
    obtain ⟨j,l,t⟩ := h (f m) (p _ (Nat.le_refl _))
    refine ⟨fun i => if i=m+1 then j else f i,?_,?_⟩
    · intro i u
      dsimp only
      rcases Nat.eq_or_lt_of_le u with a|a
      · rw [if_pos a];exact l
      rw [if_neg (Nat.ne_of_lt a)];exact p i (Nat.le_of_lt_succ a)
    intro i u
    dsimp only
    rw [if_neg (Nat.ne_of_lt u)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|a
    · rw [if_pos rfl];exact t
    rw [if_neg (Nat.ne_of_lt (Nat.succ_lt_succ a))]
    exact q i a

theorem tightLoop (h : IncomingHit n k F) : ∃ d i, HardPath n k F (Nat.succ d) i i := by
  obtain ⟨f,p,q⟩ := tightHops h (n+1)
  obtain ⟨i,j,e,l,r⟩ := FreeProofAction.PrimeOrbit.pigeon (n+1) f
    (fun x v => Nat.succ_le_succ (p x v))
  have g : ∃ d, HardPath n k F (Nat.succ d) (f j) (f i) := by
    clear r
    induction e with
    | refl =>
      exact ⟨0,.cons (p _ l) (q _ l) (.nil (p _ (Nat.le_of_succ_le l)))⟩
    | @step m _ ih =>
      obtain ⟨d,w⟩ := ih (Nat.le_of_succ_le l)
      exact ⟨d+1,.cons (p _ l) (q _ l) w⟩
  obtain ⟨d,w⟩ := g
  rw [r] at w
  exact ⟨d,_,w⟩

private theorem tightStep {r : Nat} (f : HardPath n k F r i j) (w : r=Nat.succ d) :
    ∃ l, i≤n ∧ hit k (F i) (F l) ∧ HardPath n k F d l j := by
  cases f with
  | nil _ => contradiction
  | cons u a g =>
    cases Nat.succ.inj w
    exact ⟨_,u,a,g⟩


private theorem panel3 (u : i≤n) (v : j≤n) (w : l≤n)
    (p : hit k (F i) (F j)) (q : hit k (F j) (F l)) (r : hit k (F l) (F i)) :
    (panel n k F).isSome=true := by
  apply hunt_all u v w u
  apply covers_iff.mpr
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,r⟩
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,q⟩
  exact ⟨2,by decide,r⟩

private theorem panel4 (u : i≤n) (v : j≤n) (w : l≤n) (z : d≤n)
    (p : hit k (F i) (F j)) (q : hit k (F j) (F l)) (r : hit k (F l) (F d))
    (s : hit k (F d) (F i)) : (panel n k F).isSome=true := by
  apply hunt_all u v w z
  apply covers_iff.mpr
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact ⟨3,by decide,s⟩
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,q⟩
  exact ⟨2,by decide,r⟩

/-- Only the distinguished edge may be weakened. The remaining path always
retains its original margin, so diagonal selection never compounds the loss. -/
theorem stockCompress (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (u : i≤n) (m : Nat) (b : d≤m) (p : hit (2*k) (F i) (F j))
    (e : HardPath n k F d j i) : (panel n (2*k) F).isSome=true := by
  induction m generalizing d j with
  | zero =>
    have t := Nat.eq_zero_of_le_zero b
    subst d
    cases e
    exact panel3 u u u p p p
  | succ m ih =>
    cases d with
    | zero => exact ih (Nat.zero_le _) p e
    | succ d =>
      have g := Nat.le_of_succ_le_succ b
      obtain ⟨l,v,q,f⟩ := tightStep e rfl
      cases d with
      | zero =>
        cases f
        exact panel4 u v u v p (widen hk q) p (widen hk q)
      | succ d =>
        obtain ⟨t,w,r,f⟩ := tightStep f rfl
        have y : t≤n := by cases f <;> assumption
        rcases separated (c _ w) (c _ y) (c _ u) (stockGap r) with (s|s)|(s|s)
        · exact panel3 u v w p (widen hk q) s
        · exact ih g s (.cons w r f)
        · exact panel4 u v w y p (widen hk q) (widen hk r) s
        exact ih (Nat.le_of_succ_le g) s f

theorem panel_stock (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 0<k)
    (h : covers n k F=true) : (panel n (2*k) F).isSome=true := by
  obtain ⟨d,i,e⟩ := tightLoop (covers_iff.mp h)
  obtain ⟨j,u,p,f⟩ := tightStep e rfl
  exact stockCompress c hk u d (Nat.le_refl _) (widen hk p) f

theorem framed_stock (c : ∀ i, i≤n → Circle (X i)) (hk : 0<k)
    (f : Frame n X (2*k) F) (h : covers n k F=true) :
    ∃ p, panel n (2*k) F=some p ∧ Cert n X p := by
  have t := panel_stock (fun i b => (f i b).1) hk h
  have z : 0<2*k := mulPos (positive 1) hk
  cases g : panel n (2*k) F with
  | none => rw [g] at t; contradiction
  | some p => exact ⟨p,rfl,panel_ok c z f g⟩

#print axioms separated
#print axioms tightLoop
#print axioms stockCompress
#print axioms panel_stock
#print axioms framed_stock
#eval (covers 3 1 axes, panel 3 (2*1) axes, covers 2 1 axes, panel 2 (2*1) axes)
end Sharp
end TurnFlux
