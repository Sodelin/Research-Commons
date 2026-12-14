import WindowSlope
import WindowDual
set_option autoImplicit false
namespace EndpointMotion
open ModulusZone RelationalTail WindowSlope SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (Same Sat stable joined raw_join ends Adj)
abbrev add := AdjacentSplice.plus

def Shift (F H : Family) (l u : Value) :=
  ∀ p, (Lower F p → Lower H (add p l)) ∧ (Upper F p → Upper H (add p u)) ∧
    (Lower H (add p u) → Lower F p) ∧ (Upper H (add p l) → Upper F p)

def Couple (F H : Family) (l u : Value) :=
  ∀ n x, Late F n x → ∃ y, le l y ∧ le y u ∧ Late H n (add x y)

variable {F H : Family} {l u p x y z : Value} {k : Int}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩
  
private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)

private theorem raise (hk : 0<k) (d : Sep k p x) (h : le x y) : Sep (2*k) p y :=
  (split d y).resolve_right (fun w => noLt h (RelationalTail.pos (mulPos (positive 1) hk) w))

private theorem reduce (hk : 0<k) (d : Sep k x p) (h : le y x) : Sep (2*k) y p :=
  (split d y).resolve_left (fun w => noLt h (RelationalTail.pos (mulPos (positive 1) hk) w))

theorem back (e : Couple F H l u) (p : Value) :
    (Lower H (add p u) → Lower F p) ∧ (Upper H (add p l) → Upper F p) := by
  constructor
  · rintro ⟨k,hk,n,t⟩
    refine ⟨_,mulPos (positive 1) hk,n,?_⟩
    intro x hx
    obtain ⟨y,_,b,w⟩ := e n x hx
    exact (shiftSep p x u _).mp (raise hk (t _ w) (monotone x b))
  · rintro ⟨k,hk,n,t⟩
    refine ⟨_,mulPos (positive 1) hk,n,?_⟩
    intro x hx
    obtain ⟨y,a,_,w⟩ := e n x hx
    exact (shiftSep x p l _).mp (reduce hk (t _ w) (monotone x a))

theorem transport (s : Supply F) (c : Cauchy H) (e : Couple F H l u) : Shift F H l u := by
  intro p
  refine ⟨?_,?_,back e p⟩
  · rintro ⟨k,hk,n,t⟩
    have d := mulPos (positive 1) (mulPos (positive 1) hk)
    obtain ⟨m,j⟩ := c _ d
    obtain ⟨x,hx⟩ := s (n+m)
    obtain ⟨y,a,_,w⟩ := e (n+m) x hx
    have f := (shiftSep p x l _).mpr (t _ (lower_cutoff (Nat.le_add_right _ _) hx))
    have g := raise hk f (monotone x a)
    exact ⟨_,d,m,fun z hz => (split g z).resolve_right
      (j _ _ (lower_cutoff (Nat.le_add_left _ _) w) hz)⟩
  · rintro ⟨k,hk,n,t⟩
    have d := mulPos (positive 1) (mulPos (positive 1) hk)
    obtain ⟨m,j⟩ := c _ d
    obtain ⟨x,hx⟩ := s (n+m)
    obtain ⟨y,_,b,w⟩ := e (n+m) x hx
    have f := (shiftSep x p u _).mpr (t _ (lower_cutoff (Nat.le_add_right _ _) hx))
    have g := reduce hk f (monotone x b)
    exact ⟨_,d,m,fun z hz => (split g z).resolve_left
      (j _ _ hz (lower_cutoff (Nat.le_add_left _ _) w))⟩

#print axioms sym
#print axioms transport

-- Recast WindowAddition.join_readings with the axiom-free addition constructor.
private theorem join {G : Value → Value → Prop} {a b c x y : Value} {n : Nat}
    (l : window G a b n x) (r : window G b c n y) :
    window G a c n (add x y) := by
  obtain ⟨p,pa,pb,P⟩ := l
  obtain ⟨q,qb,qc,Q⟩ := r
  have sym {u v : Value} (h : Same u v) : Same v u := h.symm
  have adj : Adj p q := AdjacentSplice.same_trans pb (sym qb)
  have e := ends adj
  have first : Same (left (joined adj)) (left p) := by
    change (joined adj).node 0 * p.stock = p.node 0 * (p.stock*q.stock)
    rw [e.1, SignedOrderCore.slide (p.node 0) q.stock p.stock, PairArithmetic.timesComm q.stock p.stock]
  have last : Same (right (joined adj)) (right q) := by
    change (joined adj).node (joined adj).last * q.stock =
      q.node q.last * (p.stock*q.stock)
    rw [e.2, ←SignedOrderCore.slide]
  exact ⟨joined adj, AdjacentSplice.same_trans first pa, AdjacentSplice.same_trans last qc,
    raw_join adj (fun _ _ h => AdjacentSplice.stable h) P Q⟩


variable {G : Value → Value → Prop} {a b c d : Value}

theorem right (s : Supply (window G b c)) (h : Band G b c l u) :
    Couple (window G a b) (window G a c) (area b c l) (area b c u) := by
  intro n x hx
  obtain ⟨y,hy⟩ := s n
  obtain ⟨e,f⟩ := band h (at_cutoff hy)
  exact ⟨y,e,f,n,Nat.le_refl _,join (at_cutoff hx) (at_cutoff hy)⟩

theorem leftward (s : Supply (window G a b)) (h : Band G a b l u) :
    Couple (window G b c) (window G a c) (area a b l) (area a b u) := by
  intro n x hx
  obtain ⟨y,hy⟩ := s n
  obtain ⟨e,f⟩ := band h (at_cutoff hy)
  refine ⟨y,e,f,n,Nat.le_refl _,?_⟩
  rw [sym x y]
  exact join (at_cutoff hy) (at_cutoff hx)

theorem right_cut (s : Supply (window G a b)) (t : Supply (window G b c))
    (w : Cauchy (window G a c)) (h : Band G b c l u) :
    Shift (window G a b) (window G a c) (area b c l) (area b c u) :=
  transport s w (right t h)

theorem left_cut (s : Supply (window G a b)) (t : Supply (window G b c))
    (w : Cauchy (window G a c)) (h : Band G a b l u) :
    Shift (window G b c) (window G a c) (area a b l) (area a b u) :=
  transport t w (leftward s h)

#print axioms right
#print axioms leftward
#print axioms right_cut
#print axioms left_cut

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
  rw [sym x r,sym y r]
  exact monotone r h

theorem compose {K : Family} {i j : Value} (v : Couple F H l u) (w : Couple H K i j) :
    Couple F K (add l i) (add u j) := by
  intro n x hx
  obtain ⟨y,ly,yu,h⟩ := v n x hx
  obtain ⟨z,iz,zj,g⟩ := w n _ h
  rw [assoc] at g
  exact ⟨_,both ly iz,both yu zj,g⟩

-- Nested windows, independently signed and bounded outer strips. No
-- Cauchy assumption on either strip, the core, or any intermediate window.
theorem two_ends {i j : Value}
    (s : Supply (window G a b)) (t : Supply (window G b c))
    (v : Supply (window G c d)) (w : Cauchy (window G a d))
    (h : Band G a b l u) (g : Band G c d i j) :
    Shift (window G b c) (window G a d)
      (add (area a b l) (area c d i)) (add (area a b u) (area c d j)) :=
  transport t w (compose (leftward s h) (right v g))

#print axioms compose
#print axioms two_ends
end EndpointMotion
