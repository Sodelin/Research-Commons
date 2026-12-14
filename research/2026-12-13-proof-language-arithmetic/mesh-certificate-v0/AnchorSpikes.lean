import StrictGauge
set_option autoImplicit false
namespace AnchorSpikes
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open WindowSlope (le)
open AdjacentSplice (Same Sat)
open ReverseLocal (atPoint)
variable {x y z : Value} {m n : Nat} {k D : Int}

def zero : Value := ⟨0,1,positive 0⟩
def one : Value := ⟨1,1,positive 0⟩
def G (_ y : Value) := y.v=0
def square (x : Value) : Value := ⟨x.v*x.v,x.d*x.d,mulPos x.pos x.pos⟩
def Hit (x : Value) := ∃ t : Int, 0<t ∧ t*x.v=x.d
def P (x : Value) : Family := fun _ y =>
  (Hit x ∧ Same y (square x)) ∨ (¬Hit x ∧ Same y zero)

private theorem search (A B : Int) (N : Nat) :
    (∃ i : Nat, i≤N ∧ Int.ofNat (i+1)*A=B) ∨
    ∀ i : Nat, i≤N → Int.ofNat (i+1)*A≠B := by
  induction N with
  | zero =>
    by_cases p : Int.ofNat (0+1)*A=B
    · exact .inl ⟨_,Nat.le_refl _,p⟩
    exact .inr (fun i h => (Nat.eq_zero_of_le_zero h).symm ▸ p)
  | succ n ih =>
    by_cases p : Int.ofNat (n+1+1)*A=B
    · exact .inl ⟨_,Nat.le_refl _,p⟩
    rcases ih with ⟨i,h,g⟩|q
    · exact .inl ⟨i,Nat.le_succ_of_le h,g⟩
    right
    intro i h
    rcases Nat.eq_or_lt_of_le h with rfl|u
    · exact p
    exact q _ (Nat.le_of_lt_succ u)

theorem hit_or_not (x : Value) : Hit x ∨ ¬Hit x := by
  obtain ⟨N,e⟩ := oneRep x.pos
  rcases search x.v x.d N with ⟨i,_,g⟩|q
  · exact .inl ⟨_,positive i,g⟩
  right
  rintro ⟨t,pt,h⟩
  have pv := reflectPos pt (show 0<t*x.v by rw [h];exact x.pos)
  have le' := scale pt (show 1≤x.v from pv)
  rw [h,timesComm t 1,Int.one_mul] at le'
  obtain ⟨i,rfl⟩ := oneRep pt
  rw [e] at le'
  obtain ⟨s,p⟩ := Int.le.dest_sub le'
  have v := congrArg (fun a : Int => a+Int.ofNat (i+1)) p
  dsimp only at v
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at v
  have d : N+1=s+(i+1) := Int.ofNat.inj v
  have d2 : i+1 ≤ N+1 := by rw [d];exact Nat.le_add_left _ _
  exact q i (Nat.le_of_succ_le_succ d2) h

private theorem cancel {a b c : Int} (p : 0<c) (e : a*c=b*c) : a=b := by
  rw [timesComm a,timesComm b] at e
  exact anti (unscale p (by rw [e];exact refl _)) (unscale p (by rw [e];exact refl _))

private theorem move (h : Same x y) (p : Hit x) : Hit y := by
  obtain ⟨t,pt,f⟩ := p
  refine ⟨t,pt,cancel x.pos ?_⟩
  unfold Same at h
  rw [slide,←h,←slide,f,timesComm]

private theorem sq_same (h : Same x y) : Same (square x) (square y) := by
  have pair (a b : Int) : (a*a)*(b*b)=(a*b)*(a*b) := by
    rw [slide,switch a b,←slide a b]
  change x.v*x.v*(y.d*y.d)=y.v*y.v*(x.d*x.d)
  unfold Same at h
  rw [pair,pair y.v,h]

theorem readout (h : Late (atPoint P x) n y) : P x 0 y := by
  obtain ⟨_,_,t,e,⟨u,v⟩|⟨u,v⟩⟩ := h
  · exact .inl ⟨move e u,AdjacentSplice.same_trans v (sq_same e)⟩
  exact .inr ⟨fun j => u (move (show Same x t from e.symm) j),v⟩

theorem total (x : Value) : Supply (atPoint P x) ∧ Cauchy (atPoint P x) := by
  constructor
  · intro n
    rcases hit_or_not x with q|q
    · exact ⟨square x,n,Nat.le_refl _,x,rfl,.inl ⟨q,rfl⟩⟩
    exact ⟨zero,n,Nat.le_refl _,x,rfl,.inr ⟨q,rfl⟩⟩
  intro k hk
  refine ⟨0,?_⟩
  intro y z hy hz bad
  have e : Same z y := by
    rcases readout hy with ⟨p,u⟩|⟨p,u⟩ <;> rcases readout hz with ⟨q,v⟩|⟨q,v⟩
    · exact AdjacentSplice.same_trans v (show Same (square x) y from u.symm)
    · exact False.elim (q p)
    · exact False.elim (p q)
    · exact AdjacentSplice.same_trans v (show Same zero y from u.symm)
  have f := RelationalTail.pos hk bad
  unfold Same at e
  rw [e] at f
  exact noLt (refl _) f

-- The right-side slope at the anchor is squeezed between zero and x,
-- for every rational encoding and every actual readout.
theorem anchored (h : Late (atPoint P x) n y) (px : 0<x.v)
    (_hk : 0<k) (tiny : k*x.v<x.d) :
    0≤y.v ∧ k*y.v*x.d < x.v*y.d := by
  rcases readout h with ⟨_,e⟩|⟨_,e⟩
  · change y.v*(x.d*x.d)=(x.v*x.v)*y.d at e
    have py := mulPos (mulPos px px) y.pos
    rw [←e,timesComm y.v] at py
    refine ⟨weak (reflectPos (mulPos x.pos x.pos) py),?_⟩
    have u := ltScale (mulPos px y.pos) tiny
    apply ltUnscale x.pos
    rw [slide k y.v,switch x.d k,timesComm x.d (y.v*x.d),slide y.v,e]
    simp only [slide,switch,timesComm] at u ⊢
    exact u
  change y.v*1=0*y.d at e
  rw [timesComm y.v,Int.one_mul,zeroTimes] at e
  rw [e,Int.mul_zero,zeroTimes]
  exact ⟨refl _,mulPos px y.pos⟩
#print axioms hit_or_not
#print axioms total
#print axioms anchored

theorem anchor_value (h : Late (atPoint P zero) n y) : Same y zero := by
  rcases readout h with ⟨⟨i,_,w⟩,_⟩|⟨_,e⟩
  · change i*0=1 at w
    rw [Int.mul_zero] at w
    cases w
  exact e

private theorem no_hit {A N : Int} (d : 0<D) (a : 0<A)
    (l : N*A<D) (g : D<(N+1)*A) : ¬Hit ⟨A,D,d⟩ := by
  rintro ⟨t,_,h⟩
  change t*A=D at h
  by_cases w : N<t
  · have r := rightScale a (show N+1≤t from w)
    rw [h] at r
    exact noLt r g
  have r := rightScale a (order w)
  rw [h] at r
  exact noLt r l

private theorem once (a : Int) : a*1=a := by rw [timesComm,Int.one_mul]

-- For every rational neighborhood of the anchor, two points inside it
-- violate the strict secant test, even for the constant zero tag.
theorem fails {p q : Value} (l : CutAudit.lt p zero) (r : CutAudit.lt zero q) :
    ¬StrictGauge.PatchTest P G zero one p q (positive 0) := by
  intro test
  change p.v*1<0*p.d at l
  change 0*q.d<q.v*1 at r
  rw [once,zeroTimes] at l r
  let N := q.d+1
  let A := N+N
  let B := A+1
  let D := N*B
  have qn : q.d<N := refl _
  have hn : 0<N := tri q.pos (weak qn)
  have na : N<A := by
    have w := orderJoin (refl N) (show 1≤N from hn)
    exact w
  have ha : 0<A := tri hn (weak na)
  have ab : A<B := refl _
  have hb : 0<B := tri ha (weak ab)
  have d : 0<D := mulPos hn hb
  have al : 0*D≤A*1 := by rw [zeroTimes,once];exact weak ha
  have rb : B*1≤1*D := by
    rw [once,Int.one_mul]
    have e := rightScale hb (show 1≤N from hn)
    rw [Int.one_mul] at e
    exact e
  have pl : p.v*D<A*p.d := by
    have s := ltScale d l
    rw [Int.mul_zero,timesComm] at s
    exact tri s (weak (mulPos ha p.pos))
  have rq : B*q.d<q.v*D := by
    have w : B*q.d<D := by
      rw [timesComm]
      change q.d*B<N*B
      rw [timesComm q.d,timesComm N]
      exact ltScale hb qn
    have e := rightScale d (show 1≤q.v from r)
    rw [Int.one_mul] at e
    exact tri w e
  have aq : A*q.d<q.v*D := by
    exact weakStrict (rightScale q.pos (weak ab)) rq
  have u := (test D 1 d (positive 0) A B A 0 al rb ab al
    (tri (rightScale (positive 0) (weak ab)) rb) pl rq pl aq
    (AdjacentSplice.includes (show G ⟨A,D,d⟩ zero from rfl))).2
  have no : ¬Hit ⟨A,D,d⟩ := by
    apply no_hit (N:=N) d ha
    · change N*A<N*B
      exact ltScale hn ab
    · change N*(A+1)<(N+1)*A
      rw [distribute,once,distributeLeft N 1 A,Int.one_mul]
      have g := orderJoin (refl (N*A)) (show N+1≤A from na)
      rw [←asc] at g
      exact g
  let z : Value := ⟨1,N*N,mulPos hn hn⟩
  have sq : Same z (square ⟨B,D,d⟩) := by
    change 1*(N*B*(N*B))=B*B*(N*N)
    rw [Int.one_mul,slide,switch B N,←slide N N,timesComm (N*N)]
  obtain ⟨j,hj,i,small⟩ := u
  have left : Late (atPoint P ⟨A,D,d⟩) i zero :=
    ⟨i,Nat.le_refl _,_,rfl,.inr ⟨no,rfl⟩⟩
  have right : Late (atPoint P ⟨B,D,d⟩) i z :=
    ⟨i,Nat.le_refl _,_,rfl,.inl ⟨⟨N,hn,rfl⟩,sq⟩⟩
  have bad := RelationalTail.pos hj (small _ (PrimitiveIncrement.late.mpr ⟨z,zero,right,left,rfl⟩))
  have w : B-A=1 := by
    unfold B
    rw [comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  change (1*1+ -0*(N*N))*(1*(D*1)) < (1*((B-A)*0)+(B-A)*1)*(N*N*1) at bad
  rw [w,Int.neg_zero,zeroTimes,Int.add_zero,Int.mul_zero,Int.mul_zero,Int.one_mul,
    once D,Int.one_mul,once (N*N),Int.one_mul] at bad
  rw [comm (0:Int) 1,Int.add_zero,Int.one_mul] at bad
  change D < N*N at bad
  exact noLt (scale hn (tri (weak na) (weak ab))) bad
#print axioms anchor_value
#print axioms fails
end AnchorSpikes
