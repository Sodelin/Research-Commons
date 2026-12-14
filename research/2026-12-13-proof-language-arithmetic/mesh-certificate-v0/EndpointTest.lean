import ReverseLocal
set_option autoImplicit false
namespace EndpointTest
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (Same Sat)
open ReverseWindow (Cell)
open ReverseLocal (atPoint)

variable {G : Value → Value → Prop} {a b x y z : Value} {P : Value → Family}
variable {j D S Q l r v t : Int} {L R T : Family}

def low (d : 0<D) (s : 0<S) (hj : 0<j) (h v : Int) : Value :=
  ⟨j*(h*v)-h*S,j*(D*S),mulPos hj (mulPos d s)⟩

def high (d : 0<D) (s : 0<S) (hj : 0<j) (h v : Int) : Value :=
  ⟨j*(h*v)+h*S,j*(D*S),mulPos hj (mulPos d s)⟩

-- A derivative test at either endpoint only, on positive intervals.
-- The rational barriers are (r-l)/D times (v/S ± 1/j).
def Uniform (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, ∀ hj : 0<j, ∃ n : Nat,
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l<r → (t=l ∨ t=r) →
    (Int.ofNat n+1)*(r-l)<D → Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    let W := PrimitiveIncrement.difference (atPoint P ⟨r,D,d⟩) (atPoint P ⟨l,D,d⟩)
    Lower W (low d s hj (r-l) v) ∧ Upper W (high d s hj (r-l) v)

def Supplied (P : Value → Family) (a b : Value) :=
  ∀ t : Value, WindowSlope.le a t → WindowSlope.le t b → Supply (atPoint P t)

def Step (L R : Family) (D S j width v : Int) :=
  ∀ m, ∃ k, ∀ x, Late L k x → ∃ y, Late R m y ∧
    ∀ Q : Int, ∀ q : 0<Q, ∀ u w : Int,
      Same x ⟨u,Q,q⟩ → Same y ⟨w,Q,q⟩ → Cell D S Q j width v (w-u)

private theorem ends {Q : Int} (q : 0<Q) {u w : Int}
    (l : Same x ⟨u,Q,q⟩) (r : Same y ⟨w,Q,q⟩) :
    Same ⟨w-u,Q,q⟩ (EndpointMotion.add y (OrientedCut.neg x)) := by
  change x.v*Q=u*x.d at l
  change y.v*Q=w*y.d at r
  change (w-u)*(y.d*x.d)=(y.v*x.d + -x.v*y.d)*Q
  rw [timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg,
    subTimes,subTimes,←slide w,timesComm y.d x.d,←slide u,←l,←r]
  rw [slide y.v,timesComm Q x.d,←slide y.v,slide x.v,timesComm Q y.d,←slide x.v]


private theorem shift {x y z : Int} (h : x-y≤z) : x≤z+y := by
  have t := orderJoin h (refl y)
  rw [Int.sub_eq_add_neg,asc,comm (-y),inverse,Int.add_zero] at t
  exact t

private theorem unshift {x y z : Int} (h : x≤z+y) : x-y≤z := by
  have t := orderJoin h (refl (-y))
  rw [asc,inverse,Int.add_zero] at t
  exact t

private theorem in_band {h c : Int} {d : 0<D} {s : 0<S} {hj : 0<j} {q : 0<Q}
    (i : WindowSlope.le (low d s hj h v) ⟨c,Q,q⟩)
    (u : WindowSlope.le ⟨c,Q,q⟩ (high d s hj h v)) :
    Cell D S Q j h v c := by
  dsimp only [WindowSlope.le,low,high] at i u
  rw [subTimes,slide j (h*v),slide h S,switch c j] at i
  rw [distributeLeft,slide j (h*v),slide h S,switch c j] at u
  unfold Cell
  rw [timesSub,timesSub]
  have f := shift i
  rw [comm _ (h*(S*Q))] at f u
  exact ⟨unshift f,unshift u⟩

private theorem trans {z : Value} (h : WindowSlope.le x y) (g : WindowSlope.le y z) :
    WindowSlope.le x z := by
  have r := scale z.pos h
  have s := scale x.pos g
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

private theorem weakSame (e : Same x y) : WindowSlope.le x y := by
  unfold Same at e
  unfold WindowSlope.le
  rw [e]
  exact refl _

theorem step {h : Int} {d : 0<D} {s : 0<S} {hj : 0<j}
    (sr : Supply R)
    (i : Lower (PrimitiveIncrement.difference R L) (low d s hj h v))
    (u : Upper (PrimitiveIncrement.difference R L) (high d s hj h v)) :
    Step L R D S j h v := by
  obtain ⟨k,hk,n,f⟩ := i
  obtain ⟨e,he,t,g⟩ := u
  intro m
  refine ⟨n+t,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := sr (n+t+m)
  have z := PrimitiveIncrement.late.mpr (show PrimitiveIncrement.difference R L (n+t)
    (EndpointMotion.add y (OrientedCut.neg x)) from
      ⟨y,x,lower_cutoff (Nat.le_add_right _ _) hy,hx,rfl⟩)
  have a' := RelationalTail.pos hk (f _ (lower_cutoff (Nat.le_add_right _ _) z))
  have b' := RelationalTail.pos he (g _ (lower_cutoff (Nat.le_add_left _ _) z))
  refine ⟨y,lower_cutoff (Nat.le_add_left _ _) hy,?_⟩
  intro Q q a b t' d'
  have r := ends q t' d'
  exact in_band (q:=q)
    (trans (weak a') (weakSame (show Same _ (⟨b-a,Q,q⟩ : Value) from r.symm)))
    (trans (weakSame r) (weak b'))

#print axioms step

private theorem combine {a b c : Int}
    (i : Cell D S Q j (t-l) v (b-a)) (g : Cell D S Q j (r-t) v (c-b)) :
    Cell D S Q j (r-l) v (c-a) := by
  have f := orderJoin i.1 g.1
  have w := orderJoin i.2 g.2
  rw [←distribute,subJoin,←distributeLeft,←distributeLeft,←distributeLeft,←distributeLeft,
    close,close] at f
  rw [←distribute,subJoin,←distributeLeft,←distributeLeft,←distributeLeft,←distributeLeft,
    close,close] at w
  exact ⟨f,w⟩

private theorem shrink {h z K : Int} (k : 0<K)
    (e : Cell D S (Q*K) j h v (z*K)) : Cell D S Q j h v z := by
  unfold Cell at e
  rw [←slide (h*v) Q K,slide z K,timesComm K (D*S),←slide z (D*S),
    ←subTimes,←subTimes,←slide j,←slide j,←slide S Q,←slide h (S*Q),
    timesComm _ K,timesComm (j*_) K,timesComm (h*_) K] at e
  exact ⟨unscale k e.1,unscale k e.2⟩

private theorem lift {a : Int} {q : 0<Q} (e : Same x ⟨a,Q,q⟩) (y : Value) :
    Same x ⟨a*y.d,Q*y.d,mulPos q y.pos⟩ := by
  change x.v*Q=a*x.d at e
  change x.v*(Q*y.d)=a*y.d*x.d
  rw [←slide,e,slide,slide,timesComm x.d y.d]

theorem glue (a : Step L T D S j (t-l) v) (b : Step T R D S j (r-t) v) :
    Step L R D S j (r-l) v := by
  intro m
  obtain ⟨n,f⟩ := b m
  obtain ⟨k,g⟩ := a n
  refine ⟨k,?_⟩
  intro x hx
  obtain ⟨y,hy,i⟩ := g x hx
  obtain ⟨z,hz,w⟩ := f y hy
  refine ⟨z,hz,?_⟩
  intro Q q u c e j'
  have mid : Same y ⟨y.v*Q,Q*y.d,mulPos q y.pos⟩ := (slide _ _ _).symm
  have left := i _ _ _ _ (lift e y) mid
  have right := w _ _ _ _ mid (lift j' y)
  apply shrink y.pos
  rw [subTimes]
  exact combine left right

private theorem idle (L : Family) : Step L L D S j 0 v := by
  intro m
  refine ⟨m,fun x hx => ⟨x,hx,?_⟩⟩
  intro Q q u w e f
  change x.v*Q=u*x.d at e
  change x.v*Q=w*x.d at f
  have g : x.d*w=x.d*u := by rw [timesComm x.d w,timesComm x.d u,←e,←f]
  have eq := anti (unscale x.pos (show x.d*w≤x.d*u from g ▸ refl _))
    (unscale x.pos (show x.d*u≤x.d*w from g ▸ refl _))
  unfold Cell
  rw [eq,diag,zeroTimes,zeroTimes,zeroTimes,zeroTimes,diag,Int.mul_zero]
  exact ⟨refl _,refl _⟩

#print axioms glue
#print axioms idle

-- Common endpoint-only API for the strict test or other step producers.
def EndpointSteps (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ n : Nat,
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l<r → (t=l ∨ t=r) →
    (Int.ofNat n+1)*(r-l)<D → Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    Step (atPoint P ⟨l,D,d⟩) (atPoint P ⟨r,D,d⟩) D S j (r-l) v

theorem to_steps (h : Uniform P G a b) (q : Supplied P a b) : EndpointSteps P G a b := by
  intro j hj
  obtain ⟨n,f⟩ := h j hj
  refine ⟨n,?_⟩
  intro D S d s l r t v al rb lr edge fine g
  obtain ⟨i,u⟩ := f D S d s l r t v al rb lr edge fine g
  exact step (q _ (tri al (rightScale a.pos (weak lr))) rb) i u

theorem to_local (h : EndpointSteps P G a b) : ReverseLocal.Local P G a b := by
  intro j hj
  obtain ⟨n,f⟩ := h j hj
  refine ⟨n,?_⟩
  intro D S d s l r t v al rb il ir fine g
  have start : Step (atPoint P ⟨l,D,d⟩) (atPoint P ⟨t,D,d⟩) D S j (t-l) v := by
    by_cases p : l<t
    · apply f _ _ d s l t t v al (tri (rightScale b.pos ir) rb) p (.inr rfl) _ g
      exact weakStrict (scale (positive n) (orderJoin ir (refl (-l)))) fine
    have e := anti il (order p)
    rw [e,diag]
    exact idle _
  have finish : Step (atPoint P ⟨t,D,d⟩) (atPoint P ⟨r,D,d⟩) D S j (r-t) v := by
    by_cases p : t<r
    · apply f _ _ d s t r t v (tri al (rightScale a.pos il)) rb p (.inl rfl) _ g
      exact weakStrict (scale (positive n) (orderJoin (refl r) (negOrder il))) fine
    have e := anti ir (order p)
    rw [e,diag]
    exact idle _
  exact glue start finish

theorem reverse (ab : WindowSlope.le a b) (h : Uniform P G a b)
    (sp : Supplied P a b)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v) :
    Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ p, (Lower (window G a b) p ↔
      Lower (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) ∧
      (Upper (window G a b) p ↔
      Upper (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) :=
  ReverseLocal.reverse ab (to_local (to_steps h sp)) (sp _ (refl _) ab)
    (sp _ ab (refl _)) cl cr tags

#print axioms to_steps
#print axioms to_local
#print axioms reverse
end EndpointTest
