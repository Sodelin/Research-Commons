import LatticeGaugeCheck
set_option autoImplicit false
namespace HybridGaugeRoster
open ModulusZone (Value)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open GaugeConnectivity (Ball)
open GaugeBalls (Finite)
open RationalDensity (Graph Dense)
open CompactLocalGauge (HasTag)
open LocalGaugeCancellation (Local)
open LatticeGaugeCheck (Chart check)
open Spike.Stack (transV)
variable {a b l u : Value} {R : Value → Nat → Prop} {n : Nat}

def Slice (a b l u : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∃ N : Nat, ∃ T : Nat → Value, ∃ M : Nat → Nat, ∀ x, le l x → le x u →
    ∃ i, i<N ∧ le a (T i) ∧ le (T i) b ∧ R (T i) (M i) ∧ Ball n (M i) (T i) x

private theorem shifted (i N : Nat) : (N+i)-N=i := by
  induction N with
  | zero => exact Nat.zero_add i
  | succ N e => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub];exact e

theorem append (f : Slice a b l u R n) {r : Value} (g : Slice a b u r R n) :
    Slice a b l r R n := by
  obtain ⟨N,T,M,f⟩ := f
  obtain ⟨K,S,J,g⟩ := g
  refine ⟨N+K,fun i=>if i<N then T i else S (i-N),
    fun i=>if i<N then M i else J (i-N),?_⟩
  intro x lx xr
  by_cases e : x.v*u.d<u.v*x.d
  · obtain ⟨i,h,v⟩ := f x lx (weak e)
    refine ⟨i,Nat.lt_of_lt_of_le h (Nat.le_add_right _ _),?_⟩
    dsimp only
    rw [if_pos h,if_pos h]
    exact v
  obtain ⟨i,h,v⟩ := g x (order e) xr
  refine ⟨N+i,Nat.add_lt_add_left h N,?_⟩
  dsimp only
  simp only [if_neg (Nat.not_lt_of_ge (Nat.le_add_right N i)),shifted]
  exact v

theorem lift (al : le a l) (ub : le u b) (f : Finite l u R n) : Slice a b l u R n := by
  obtain ⟨N,T,M,f⟩ := f
  refine ⟨N,T,M,?_⟩
  intro x lx xu
  obtain ⟨i,h,lt,tu,r,g⟩ := f x lx xu
  exact ⟨i,h,transV al lt,transV tu ub,r,g⟩

theorem bridge (t : Value) (m : Nat) (at' : le a t) (tb : le t b)
    (r : R t m) (lc : Ball n m t l) (uc : Ball n m t u) :
    Slice a b l u R n :=
  ⟨1,fun _=>t,fun _=>m,fun _ lx xu=>⟨0,Nat.lt_succ_self _,at',tb,r,GaugeCompact.convex lc uc lx xu⟩⟩

/-- Separate good-tag ranks on the two flanks, plus one real bridge chart.
    Nothing is required to be dense inside the central piece. -/
theorem finite (al : le a l) (lu : le l u) (ub : le u b)
    (left : ∃ m : Nat, Dense (fun t _=>R t m) a l)
    (right : ∃ m : Nat, Dense (fun t _=>R t m) u b)
    (central : ∃ t m, le a t ∧ le t b ∧ R t m ∧ Ball n m t l ∧ Ball n m t u) :
    Finite a b R n := by
  obtain ⟨ml,fl⟩ := left
  obtain ⟨mr,fr⟩ := right
  obtain ⟨t,m,at',tb,s,g,h⟩ := central
  have extract {x y : Value} {m : Nat} (xy : le x y) (f : Dense (fun t _=>R t m) x y) :
      Finite x y R n := by
    obtain ⟨N,T,M,c⟩ := CompactLocalGauge.dense_rank_cover (n:=n) (m:=m) xy f
    refine ⟨N,T,M,?_⟩
    intro z xz zy
    obtain ⟨i,hi,xt,ty,r,v⟩ := c z xz zy
    exact ⟨i,hi,xt,ty,r.1.symm ▸ r.2,v⟩
  exact append (lift (refl _) (transV lu ub) (extract al fl))
    (append (bridge t m at' tb s g h) (lift (transV al lu) (refl _) (extract ub fr)))

private theorem choose_list {A : Type} {F : Nat → A → Prop} (N : Nat)
    (h : ∀ i, i≤N → ∃ c,F i c) : ∃ cs : List A,∀ i, i≤N → ∃ c ∈ cs,F i c := by
  induction N with
  | zero =>
    obtain ⟨c,e⟩ := h 0 (Nat.le_refl _)
    exact ⟨[c],fun i hi=>⟨c,.head _,Nat.eq_zero_of_le_zero hi ▸ e⟩⟩
  | succ n ih =>
    obtain ⟨cs,z⟩ := ih (fun i p=>h i (Nat.le_trans p (Nat.le_succ _)))
    obtain ⟨c,e⟩ := h (n+1) (Nat.le_refl _)
    refine ⟨c::cs,?_⟩
    intro i p
    cases Nat.eq_or_lt_of_le p with
    | inl e' => subst i;exact ⟨c,.head _,e⟩
    | inr p =>
      obtain ⟨c,m,q⟩ := z i (Nat.le_of_lt_succ p)
      exact ⟨c,.tail _ m,q⟩

private theorem cast_le {i n : Nat} (h : i≤n) : Int.ofNat i ≤ Int.ofNat n := by
  induction h with
  | refl => exact refl _
  | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))

/-- Compile a genuine finite cover into an actual accepted lattice roster.
    Only finitely many admissibility witnesses are copied; no decidability
    of the local analytic predicate R is assumed. -/
theorem roster (ab : le a b) (f : Finite a b R n) :
    ∃ D U : Int, ∃ N : Nat, ∃ d : 0<D, Same ⟨U,D,d⟩ a ∧ Same ⟨U+Int.ofNat N,D,d⟩ b ∧
      ∃ cs : List (Chart a b R n D),check cs U N=true := by
  obtain ⟨D,U,V,d,uv,la,rb,atlas⟩ := GaugeFiniteAtlas.compile ab (GaugeBalls.intervals f)
  obtain ⟨N,e⟩ := Int.le.dest_sub uv
  have right : U+Int.ofNat N=V := by
    change V-U=Int.ofNat N at e
    rw [←e,Int.sub_eq_add_neg,comm U,asc,comm (-U),inverse,Int.add_zero]
  let Q (i : Nat) (c : Chart a b R n D) :=
    c.lo<U+Int.ofNat i ∧ U+Int.ofNat i<c.hi
  have give (i : Nat) (hi : i≤N) : ∃ c,Q i c := by
    let x : Value := ⟨U+Int.ofNat i,D,d⟩
    have ax : le a x := by
      apply GaugeReplay.carryLe la rfl
      change U*D≤(U+Int.ofNat i)*D
      exact rightScale d (by
        have q := orderJoin (refl U) (show 0≤Int.ofNat i from Int.NonNeg.mk _)
        rw [Int.add_zero] at q
        exact q)
    have xb : le x b := by
      apply GaugeReplay.carryLe rfl rb
      change (U+Int.ofNat i)*D≤V*D
      rw [←right]
      exact rightScale d (orderJoin (refl U) (cast_le hi))
    obtain ⟨L,H,t,m,⟨p,q⟩,at',tb,z,f⟩ := atlas x ax xb
    have peel {x y : Int} (e : x*D<y*D) : x<y := by
      rw [timesComm x D,timesComm y D] at e
      exact ltUnscale d e
    exact ⟨⟨L,H,t,m,at',tb,z,f⟩,peel p,peel q⟩
  obtain ⟨cs,c⟩ := choose_list N give
  exact ⟨D,U,N,d,la,right.symm ▸ rb,cs,(LatticeGaugeCheck.check_iff cs U N).mpr c⟩

def Hybrid (G : Graph) (P : Value → Value) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∀ x y, le a x → lt x y → le y b →
    let R := HasTag G (Local P a b j)
    ∃ l u, le x l ∧ le l u ∧ le u y ∧
      (∃ ml, Dense (fun t _=>R t ml) x l) ∧
      (∃ mr, Dense (fun t _=>R t mr) u y) ∧
      ∃ t m, le x t ∧ le t y ∧ R t m ∧ Ball n m t l ∧ Ball n m t u

theorem checked {G : Graph} {P : Value → Value} (h : Hybrid G P a b) :
    LatticeGaugeCheck.CheckedRosters G P a b := by
  intro j hj n x y ax xy yb
  obtain ⟨l,u,xl,lu,uy,d,e,z⟩ := h j hj n x y ax xy yb
  exact roster (weak xy) (finite xl lu uy d e z)

theorem exact {G : Graph} {P : Value → Value} (g : OrdinaryFreeSeam.Integrates G a b)
    (h : Hybrid G P a b) :
    RationalCancellationTransfer.RationalExact G a b (CompletedPacket.increment P) :=
  LatticeGaugeCheck.exact g (checked h)

theorem from_dense {G : Graph} {P : Value → Value}
    (h : ∀ j : Int, 0<j → ∃ m : Nat, Dense (fun t v=>G t v ∧ Local P a b j t v m) a b) :
    Hybrid G P a b := by
  intro j hj n x y ax xy yb
  obtain ⟨m,g⟩ := h j hj
  have h : Dense (fun t v=>G t v ∧ Local P a b j t v m) x y :=
    FreeReflection.interior g ax xy yb (fun _ _ _ _ h=>h)
  obtain ⟨z,zy,xz⟩ := (CutHost.rat x).core.right y xy
  obtain ⟨t,v,xt,ty,p,q,r⟩ := h z x y (weak xz) (weak zy) xz zy
  have self (k : Nat) : ¬RelationalTail.Sep (MixedMesh.stage k) t t :=
    fun h=>noLt (refl _) (RelationalTail.pos (positive k) h)
  have b : Ball n m t t := ⟨⟨self n,self m⟩,⟨self n,self m⟩⟩
  exact ⟨t,t,xt,refl _,ty,
    ⟨m,FreeReflection.interior h (refl _) p ty (fun _ v _ _ h=>⟨v,h⟩)⟩,
    ⟨m,FreeReflection.interior h xt q (refl _) (fun _ v _ _ h=>⟨v,h⟩)⟩,
    t,m,xt,ty,⟨v,r⟩,b,b⟩

#print axioms from_dense
#print axioms checked
#print axioms exact
#print axioms append
#print axioms finite
#print axioms roster
end HybridGaugeRoster
