import WindowSlope
set_option autoImplicit false
namespace WindowSlope
open ModulusZone RelationalTail AdjacentSplice SignedOrderCore PairArithmetic
open WindowAddition CoordinateStocks OverlayGeometry ArbitraryTag

variable {G : Value → Value → Prop} {a b l u x y : Value}

private theorem one (z : Int) : 1*z=z := by
  have e := next 0 z
  change 1*z=0*z+z at e
  rw [zeroTimes,comm 0,Int.add_zero] at e
  exact e

private theorem step (z d : Int) : (z+1)*d-z*d=d := by
  rw [distributeLeft,one,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]

private theorem smallCell {q s : Value} (h : lt q s) :
    ∃ N D : Int, ∃ d : 0<D, 1<D ∧ Same q ⟨N,D,d⟩ ∧ le ⟨N+1,D,d⟩ s := by
  let K := 2*s.d
  have t := mulPos (positive 1) s.pos
  have d : 0<K*q.d := mulPos t q.pos
  have f := scale s.pos (show 1≤q.d from q.pos)
  rw [timesComm s.d,one] at f
  have e := scale (positive 1) (tri (show 1≤s.d from s.pos) f)
  have high : 1<K*q.d := by
    unfold K
    rw [slide]
    exact e
  refine ⟨K*q.v,K*q.d,d,high,?_,?_⟩
  · change q.v*(K*q.d)=K*q.v*q.d
    rw [switch q.v K,slide K q.v]
  change (K*q.v+1)*s.d≤s.v*(K*q.d)
  rw [distributeLeft,one,slide,switch s.v K]
  have v := scale t (show q.v*s.d+1≤s.v*q.d from h)
  rw [distribute,timesComm _ (1:Int),one] at v
  have big := rightScale s.pos (show (1:Int)≤2 from positive 1)
  rw [one] at big
  exact tri (orderJoin (refl _) big) v

private theorem monoRight {r q s : Value} (h : le r q) (g : lt q s) : lt r s := by
  have t := scale s.pos h
  have v := ltScale r.pos g
  rw [switch s.d r.v,timesComm s.d q.d,switch r.v q.d,switch s.d q.v,timesComm s.d r.d,switch q.v r.d] at t
  rw [switch r.d s.v,timesComm r.d q.d,switch s.v q.d] at v
  exact ltUnscale q.pos (weakStrict t v)

private theorem tagBound {N D : Int} (d : 0<D) (high : 1<D)
    (g : Sat G ⟨N,D,d⟩ y)
    (h : ∀ z, window G ⟨N,D,d⟩ ⟨N+1,D,d⟩ 0 z →
      lt (area ⟨N,D,d⟩ ⟨N+1,D,d⟩ l) z ∧ lt z (area ⟨N,D,d⟩ ⟨N+1,D,d⟩ u)) :
    le l y ∧ le y u := by
  let p : Native := ⟨D,d,1,fun i => N+Int.ofNat i,fun i _ => by change N+Int.ofNat i≤N+(Int.ofNat i+1);rw [←asc]; exact weak (show N+Int.ofNat i<N+Int.ofNat i+1 from refl _)⟩
  have h0 : p.node 0=N := Int.add_zero _
  have h1 : p.node (0+1)=N+1 := rfl
  have width : p.node 1-p.node 0=1 := by
    rw [h0,h1,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  let T : Table (Sat G) p :=
    ⟨y.d,y.pos,1,fun _ => N,fun _ => y.v,
    fun i hi => by
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),h0,h1]
      exact ⟨refl _,weak (show N<N+1 from refl _)⟩,
    fun i hi => by
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),width]
      exact refl _,fun _ _ => g⟩
  have z : (read T).v=y.v := by
    change 0+(p.node 1-p.node 0)*y.v=y.v
    rw [width,one,comm,Int.add_zero]
  have t := h _ ⟨p,by change p.node 0*D=N*D;rw [h0],rfl,T,high,rfl⟩
  rw [lt,lt,z] at t
  dsimp only [area,delta] at t
  rw [step] at t
  change D*l.v*(D*y.d)<y.v*(D*D*l.d) ∧ y.v*(D*D*u.d)<D*u.v*(D*y.d) at t
  have l' := t.1
  have u' := t.2
  rw [slide D l.v,switch l.v,←slide D D,switch y.v] at l'
  rw [slide D u.v,switch u.v,←slide D D,switch y.v] at u'
  exact ⟨unscale (mulPos d d) (weak l'),unscale (mulPos d d) (weak u')⟩

def StageZero (G : Value → Value → Prop) (x y : Value) :=
  ∀ l u, lt l y → lt y u → ∃ r s, lt r x ∧ lt x s ∧
    ∀ a b, le r a → lt a b → le b s →
    ∀ z, window G a b 0 z → lt (area a b l) z ∧ lt z (area a b u)

theorem local_iff : Local G x y ↔ StageZero G x y := by
  constructor
  · intro h l u lo hi
    obtain ⟨r,s,e,f,g⟩ := all_secants h lo hi
    exact ⟨r,s,e,f,fun a b d i j => (g a b d i j).1 0⟩
  intro h l u lo hi
  obtain ⟨r,s,e,f,g⟩ := h l u lo hi
  have a := scale (mulPos x.pos s.pos) (show 1≤s.v*x.d-x.v*s.d from (gap _ _).mp f)
  rw [timesComm _ (1:Int),one] at a
  obtain ⟨i,j⟩ := halve (show Sep (x.d*s.d) x s from a)
  have k := mulPos (positive 1) (mulPos x.pos s.pos)
  refine ⟨r,mid x s,e,RelationalTail.pos k i,?_⟩
  intro q v w rq qs
  obtain ⟨N,D,d,high,same,t⟩ := smallCell (monoRight qs (RelationalTail.pos k j))
  have gr : Sat G ⟨N,D,d⟩ v := ⟨q,v,w,same,rfl⟩
  refine tagBound d high gr (g _ _ ?_ ?_ t)
  · have f' : le q ⟨N,D,d⟩ := by
      unfold le
      rw [show q.v*D=N*q.d from same]
      exact refl _
    have sw := scale d rq
    have tw := scale r.pos f'
    change r.d*(q.v*D)≤r.d*(N*q.d) at tw
    rw [switch D r.v,timesComm D q.d,switch r.v q.d,switch D q.v,timesComm D r.d,switch q.v r.d] at sw
    rw [switch r.d N,timesComm r.d q.d,switch N q.d] at tw
    exact unscale q.pos (tri sw tw)
  · change N*D<(N+1)*D
    rw [distributeLeft,one]
    exact orderJoin (refl _) d
#print axioms local_iff
end WindowSlope
