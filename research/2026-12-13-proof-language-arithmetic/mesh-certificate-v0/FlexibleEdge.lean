import ReverseLocal
set_option autoImplicit false
namespace FlexibleEdge
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open AdjacentSplice (Same Sat)
open ReverseWindow (Cell)
open ReverseLocal (atPoint)

variable {D S U Q j W v u w r t : Int} {x y z : Value}

private theorem twice (a : Int) : 2*a = a+a := by
  change (1+1:Int)*a = _
  rw [distributeLeft,Int.one_mul]

private theorem combine {a b c m j : Int}
    (l : 2*j*(a-b)≤m) (r : 2*j*(b-c)≤m) :
    j*(a-c)≤m := by
  have h := orderJoin r l
  rw [←distribute,close,slide,←twice m] at h
  exact unscale (positive 1) h

private theorem adjust (hs : 0<S) (hu : 0<U) (hq : 0<Q) (hw : 0<W)
    (h : 2*j*D*(t*Q-r*U) ≤ Q*U) :
    2*j*(t*(D*S)*Q-r*(D*S)*U) ≤ W*(S*Q)*U := by
  have s := rightScale (mulPos hs (mulPos (hq) hu)) (show 1≤W from hw)
  rw [Int.one_mul] at s
  have u := scale hs h
  simp only [timesSub,subTimes,slide,timesComm,switch] at u s ⊢
  exact tri u s

theorem swap (hs : 0<S) (hu : 0<U) (hq : 0<Q) (hw : 0<W)
    (e : Cell D S U (2*j) W v t)
    (l : 2*j*D*(t*Q-r*U)≤Q*U) (f : 2*j*D*(r*U-t*Q)≤U*Q) :
    Cell D S Q j W v r := by
  obtain ⟨a,b⟩ := e
  have a' := rightScale hq a
  have b' := rightScale hq b
  have p := adjust hs hu hq hw l
  have q := adjust hs hq hu hw f
  constructor
  · apply unscale hu
    have i : 2*j*(W*v*Q*U-t*(D*S)*Q) ≤ W*(S*Q)*U := by
      simp only [timesSub,subTimes,slide,timesComm,switch] at a' ⊢
      exact a'
    have d := combine i p
    simp only [timesSub,subTimes,slide,timesComm,switch] at d ⊢
    exact d
  · apply unscale hu
    have i : 2*j*(t*(D*S)*Q-W*v*Q*U) ≤ W*(S*Q)*U := by
      simp only [timesSub,subTimes,slide,timesComm,switch] at b' ⊢
      exact b'
    rw [slide W (S*U),slide S U,timesComm U Q,←slide S Q U,←slide W] at q
    have d := combine q i
    simp only [timesSub,subTimes,slide,timesComm,switch] at d ⊢
    exact d


private theorem widen {p q : Value} (h : Same x p) (g : Same y q)
    (hj : 0<j) (a : Sep j p q) : Sep (2*(2*j)) x y := by
  have f := mulPos (positive 1) hj
  have i := mulPos (positive 1) f
  have b := (RelationalTail.split a x).resolve_left
    (fun bad => noLt (show x.v*p.d≤p.v*x.d from h ▸ refl _) (RelationalTail.pos f bad))
  exact (RelationalTail.split b y).resolve_right
    (fun bad => noLt (show q.v*y.d≤y.v*q.d from g ▸ refl _) (RelationalTail.pos i bad))

private theorem trim {a b c d : Int} (h : a=b) :
    a-c-(b-d)=d-c := by
  rw [h,Int.sub_eq_add_neg,diff,close]

theorem change_start (hd : 0<D) (hs : 0<S) (hj : 0<j) (hu : 0<U) (hq : 0<Q)
    (hw : 0<W) (sx : Same x ⟨u,U,hu⟩) (sy : Same y ⟨w,U,hu⟩)
    (sz : Same z ⟨r,Q,hq⟩) (sy' : Same y ⟨t,Q,hq⟩)
    (e : Cell D S U (2*j) W v (w-u))
    (near : MovingWindow.Near (2*(2*(2*j*D))) x z) :
    Cell D S Q j W v (t-r) := by
  have eq : w*Q=t*U := AdjacentSplice.same_trans
    (show Same ⟨w,U,hu⟩ y from sy.symm) sy'
  have d := mulPos (mulPos (positive 1) hj) hd
  apply swap hs hu hq hw e
  · rw [subTimes,subTimes,trim eq,timesComm Q U]
    exact order (fun bad => near.1 (widen sx sz d (weak bad)))
  · rw [subTimes,subTimes,trim eq.symm,timesComm U Q]
    exact order (fun bad => near.2 (widen sz sx d (weak bad)))

variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

-- A single independently chosen pair at each requested tail. There is no
-- demand that an edge start at any previously observed reading, and its
-- stock need not agree with another edge. Zero-width edges are omitted.
def Good (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ n : Nat,
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l≤t → t≤r → l<r →
    (Int.ofNat n+1)*(r-l)<D → Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    ∀ m, ∃ x y, Late (atPoint P ⟨l,D,d⟩) m x ∧ Late (atPoint P ⟨r,D,d⟩) m y ∧
      ∃ Q : Int, ∃ q : 0<Q, ∃ u w : Int, Same x ⟨u,Q,q⟩ ∧ Same y ⟨w,Q,q⟩ ∧
        Cell D S Q j (r-l) v (w-u)

theorem transition
    (c : ∀ x, WindowSlope.le a x → WindowSlope.le x b → Cauchy (atPoint P x))
    (g : Good P G a b) : ReverseLocal.Local P G a b := by
  intro j hj
  have f := mulPos (positive 1) hj
  obtain ⟨n,p⟩ := g _ f
  refine ⟨n,?_⟩
  intro D S d s l r t v al rb lt tr fine tag m
  by_cases lr : l<r
  · have lb := tri (rightScale b.pos (weak lr)) rb
    have h := mulPos (positive 1) (mulPos (positive 1) (mulPos f d))
    obtain ⟨i,w⟩ := c ⟨l,D,d⟩ al lb _ h
    obtain ⟨x,y,hx,hy,U,hu,o,z,so,sz,err⟩ :=
      p D S d s l r t v al rb lt tr lr fine tag (i+m)
    refine ⟨i,?_⟩
    intro x' hx'
    refine ⟨y,lower_cutoff (Nat.le_add_left _ _) hy,?_⟩
    intro Q q u w' a' b'
    have ix := lower_cutoff (Nat.le_add_right _ _) hx
    exact change_start d s hj hu q ((gap l r).mp lr) so sz a' b' err
      ⟨w _ _ hx' ix,w _ _ ix hx'⟩
  · have e := anti (tri lt tr) (order lr)
    subst r
    refine ⟨m,?_⟩
    intro x hx
    refine ⟨x,hx,?_⟩
    intro Q q u w a' b'
    have t' : u*Q=w*Q := AdjacentSplice.same_trans
      (show Same ⟨u,Q,q⟩ x from a'.symm) b'
    rw [timesComm u,timesComm w] at t'
    have uw := anti (unscale q (show Q*u≤Q*w from t' ▸ refl _))
      (unscale q (show Q*w≤Q*u from t' ▸ refl _))
    unfold Cell
    rw [uw,diag,diag,zeroTimes,zeroTimes,zeroTimes,zeroTimes,diag,Int.mul_zero]
    exact ⟨refl _,refl _⟩


theorem reverse (ab : WindowSlope.le a b) (g : Good P G a b)
    (c : ∀ x, WindowSlope.le a x → WindowSlope.le x b → Cauchy (atPoint P x))
    (l : Supply (atPoint P a)) (r : Supply (atPoint P b))
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v) :
    Cauchy (WindowAddition.window G a b) ∧ CutShape.IsCut (WindowAddition.window G a b) ∧
    ∀ p, (Lower (WindowAddition.window G a b) p ↔
      Lower (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) ∧
      (Upper (WindowAddition.window G a b) p ↔
      Upper (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) :=
  ReverseLocal.reverse ab (transition c g) l r (c a (refl _) ab) (c b ab (refl _)) tags

#print axioms swap
#print axioms change_start
#print axioms transition
#print axioms reverse
end FlexibleEdge
