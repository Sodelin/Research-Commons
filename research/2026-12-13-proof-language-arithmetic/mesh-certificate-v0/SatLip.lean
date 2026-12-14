import AdjacentSplice
set_option autoImplicit false
namespace AdjacentSplice
open PairArithmetic SignedOrderCore CoordinateStocks ModulusZone ArbitraryTag

def delta (x y : Value) := x.v*y.d-y.v*x.d
def den (x y : Value) := x.d*y.d

private theorem delta_transport {x y a b : Value} (h : Same x a) (k : Same y b) :
    den a b*delta x y = den x y*delta a b := by
  unfold den delta
  have swap {x a : Value} (h : Same x a) (u v : Int) :
      a.d*u*(x.v*v) = x.d*v*(a.v*u) := by
    calc
      _ = (x.v*a.d)*(u*v) := by rw [slide,switch u x.v,switch a.d x.v,slide]
      _ = (a.v*x.d)*(u*v) := by rw [show x.v*a.d=a.v*x.d from h]
      _ = _ := by rw [slide,switch a.v x.d,timesComm u v,slide x.d v,switch v a.v]
  rw [timesSub,timesSub,swap h,timesComm a.d b.d,swap k,timesComm y.d x.d]

private theorem mono {M a b : Int} (p : 0≤M) (q : a≤b) : M*a≤M*b := by
  by_cases e : 0<M
  · exact scale e q
  · rw [anti (order e) p,zeroTimes,zeroTimes]
    exact refl _

private theorem transfer {P Q R S Z W M H I : Int}
    (p : 0<P) (q : 0<Q) (r : 0<R) (s : 0<S) (m : 0≤M)
    (bound : P*Z ≤ Q*(M*I))
    (dz : S*Z=Q*W)
    (di : R*I≤P*H) :
    R*W ≤ S*(M*H) := by
  have a := scale (mulPos s r) bound
  have b := scale (mulPos s q) (mono m di)
  apply unscale (mulPos p q)
  have e : P*Q*(R*W) = S*R*(P*Z) := by
    rw [slide,switch Q R,switch P R,←dz,slide S R,switch S R,switch P S]
  have f : S*R*(Q*(M*I))= S*Q*(M*(R*I)) := by
    rw [slide S R,switch R Q,switch R M,←slide S Q]
  have g : S*Q*(M*(P*H))=P*Q*(S*(M*H)) := by
    rw [slide S Q,switch M P,switch Q P,switch S P,switch S Q,←slide P Q]
  rw [e,←g]
  rw [f] at a
  exact tri a b

private theorem lip_nonneg {G : Value → Value → Prop} {M : Int}
    (lip : Lip G M) {x u : Value} (a : G x u) : 0≤M := by
  have h := lip x x u u a a 1 (by rw [diag]; decide) (by rw [diag]; decide)
  rw [diag,Int.mul_zero,timesComm M,Int.one_mul] at h
  apply unscale (mulPos u.pos u.pos)
  rw [Int.mul_zero]
  exact h

theorem lip_sat {G : Value → Value → Prop} {M : Int} (lip : Lip G M) : Lip (Sat G) M := by
  intro x y u v a b H lo hi
  obtain ⟨x',u',hx,xx,uu⟩ := a
  obtain ⟨y',v',hy,yy,vv⟩ := b
  let P := den x' y'
  let R := den x y
  let I := delta x' y'
  have hp : 0<P := mulPos x'.pos y'.pos
  have hr : 0<R := mulPos x.pos y.pos
  have d : R*I=P*delta x y := delta_transport xx yy
  have step (J : Int) (l : -J≤I) (h : I≤J) (e : R*J≤P*H) :
      den x y*delta u v ≤ den u v*(M*H) :=
    transfer hp (mulPos u'.pos v'.pos) hr (mulPos u.pos v.pos) (lip_nonneg lip hx)
      (lip _ _ _ _ hx hy J l h) (delta_transport uu vv) e
  by_cases c : I<0
  · have w := negOrder (weak c)
    rw [Int.neg_zero] at w
    apply step (-I) (by rw [Int.neg_neg];exact refl _) (tri (weak c) w)
    have t := negOrder (scale hp lo)
    rw [timesNeg,Int.neg_neg] at t
    rw [timesNeg,d]
    exact t
  · have w := negOrder (order c)
    rw [Int.neg_zero] at w
    apply step I (tri w (order c)) (refl _)
    rw [d]
    exact scale hp hi
theorem same_trans {x y z : Value} (h : Same x y) (k : Same y z) : Same x z := by
  have t : y.d*(x.v*z.d)=y.d*(z.v*x.d) := by
    unfold Same at h k
    rw [switch y.d x.v,←slide,h,slide,timesComm x.d z.d,←slide,k,slide,switch z.v y.d]
  exact anti (unscale y.pos (by rw [t]; exact refl _)) (unscale y.pos (by rw [t]; exact refl _))

theorem includes {G : Value → Value → Prop} {x y : Value} (h : G x y) : Sat G x y :=
  ⟨x,y,h,rfl,rfl⟩

theorem stable {G : Value → Value → Prop} {x y : Value} (h : Sat (Sat G) x y) :
    Sat G x y := by
  obtain ⟨a,b,⟨u,v,hg,hu,hv⟩,ha,hb⟩ := h
  exact ⟨u,v,hg,same_trans hu ha,same_trans hv hb⟩

theorem sat_cofinal {G : Value → Value → Prop}
    (supply : ∀ x : Value, 0≤x.v → x.v≤x.d → ∃ y, G x y) :
    RelationalTail.Supply (IntegralReadouts.outputs (Sat G)) := by
  apply IntegralReadouts.cofinal
  · intro x h k
    obtain ⟨y,hy⟩ := supply x h k
    exact ⟨y,includes hy⟩
  · intro x y z h k
    exact stable ⟨x,y,h,rfl,k⟩

theorem sat_cauchy {G : Value → Value → Prop} {M : Int} (lip : Lip G M) :
    RelationalTail.Cauchy (IntegralReadouts.outputs (Sat G)) :=
  IntegralReadouts.cauchy (lip_sat lip)

#print axioms lip_sat
#print axioms same_trans
#print axioms includes
#print axioms stable
#print axioms sat_cofinal
#print axioms sat_cauchy
end AdjacentSplice
