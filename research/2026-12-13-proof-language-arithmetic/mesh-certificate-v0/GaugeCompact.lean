import GaugeSupremum
import GaugeLast
set_option autoImplicit false
namespace GaugeCompact
open ModulusZone (Value)
open SignedOrderCore PairArithmetic GaugeConnectivity GaugeFront GaugeSupremum
open WindowSlope (le)
open CutAudit (lt)
variable {a b x y z t : Value} {R : Value → Nat → Prop} {n m : Nat}

private theorem ltle (p : lt x y) (q : le y z) : lt x z := by
  have u := ltScale z.pos p
  have v := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at u v ⊢
  exact tri u v

private theorem lelt (p : le x y) (q : lt y z) : lt x z := by
  have u := scale z.pos p
  have v := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at u v ⊢
  exact weakStrict u v

theorem convex (hx : Ball n m t x) (hy : Ball n m t y)
    (u : le x z) (v : le z y) : Ball n m t z :=
  GaugeBalls.chart.mp ⟨ltle (GaugeBalls.chart.mpr hx).1 u,
    lelt v (GaugeBalls.chart.mpr hy).2⟩

private def partialCover (a b : Value) (R : Value → Nat → Prop) (n : Nat) (x : Value) :=
  ∃ N : Nat, ∃ T : Nat → Value, ∃ M : Nat → Nat, ∀ z, le a z → le z x →
    ∃ i, i<N ∧ le a (T i) ∧ le (T i) b ∧ R (T i) (M i) ∧ Ball n (M i) (T i) z

private theorem extract (p : Path a b R n x)
    (hit : ∃ t m, le a t ∧ le t b ∧ R t m ∧ Ball n m t a) :
    partialCover a b R n x := by
  induction p with
  | start =>
    obtain ⟨t,m,l,r,q,e⟩ := hit
    exact ⟨1,fun _ => t,fun _ => m,fun _ u v =>
      ⟨0,Nat.lt_succ_self _,l,r,q,convex e e u v⟩⟩
  | @step u v _ _ _ patch ih =>
    obtain ⟨N,T,M,c⟩ := ih
    obtain ⟨t,m,l,r,q,e,f⟩ := patch
    refine ⟨N+1,fun i => if i=N then t else T i,fun i => if i=N then m else M i,?_⟩
    intro z az zv
    by_cases h : u.v*z.d<z.v*u.d
    · refine ⟨N,Nat.lt_succ_self _,?_⟩
      dsimp only
      rw [if_pos rfl,if_pos rfl]
      exact ⟨l,r,q,convex e f (weak h) zv⟩
    obtain ⟨i,hi,s⟩ := c _ az (order h)
    refine ⟨i,Nat.lt_succ_of_lt hi,?_⟩
    dsimp only
    rw [if_neg (Nat.ne_of_lt hi),if_neg (Nat.ne_of_lt hi)]
    exact s

theorem finite (ab : le a b) (c : Charts a b R n) (g : Locate a b R n) :
    GaugeBalls.Finite a b R n := by
  have p := path ab c g
  apply extract p
  have lo : ∀ x, lt x a → L a b R n x := fun _ h => ⟨a,.start,h⟩
  have hi : ∀ y, lt b y → U a b R n y := by
    intro y h
    refine ⟨b,h,?_⟩
    rintro ⟨x,q,t⟩
    cases q with
    | start => exact noLt ab t
    | step _ _ ub _ => exact noLt ub t
  obtain ⟨l,h,t,m,⟨x,q,lx⟩,⟨u,uh,neg⟩,at',tb,r,ok⟩ := c _ _ (core g) lo hi
  have xu : le x u := order (fun e => neg ⟨x,q,e⟩)
  obtain ⟨ax,xb⟩ : le a x ∧ le x b := by
    cases q with
    | start => exact ⟨refl _,ab⟩
    | step _ al ub _ => exact ⟨al,ub⟩
  have k := ok x ax xb lx (lelt xu uh)
  -- The supplied chart above need not contain a. Instead seed extraction
  -- with the first patch encountered on a nonempty path.
  have first {y : Value} (w : Path a b R n y) :
      y=a ∨ ∃ t m, le a t ∧ le t b ∧ R t m ∧ Ball n m t a := by
    induction w with
    | start => exact .inl rfl
    | step _ _ _ e ih =>
      rcases ih with rfl|s
      · obtain ⟨z,i,f,d,r,b',_⟩ := e
        exact .inr ⟨z,i,f,d,r,b'⟩
      exact .inr s
  rcases first p with h|s
  · rw [h] at xb
    exact ⟨t,m,at',tb,r,convex k k xb ax⟩
  exact s
#print axioms convex
#print axioms finite

private theorem diag {i : Nat} : GaugeFront.closeAt n i x x :=
  ⟨fun s => noLt (refl _) (RelationalTail.pos (positive n) s),
    fun s => noLt (refl _) (RelationalTail.pos (positive i) s)⟩

private theorem conn (w : Reach a b R n x) : le a x ∧ Path a b R n x := by
  induction w with
  | start => exact ⟨refl _,.start⟩
  | @grow u v m _ uv vb e s ih =>
    have av : le a v := by
      have p := scale v.pos ih.1
      have q := scale a.pos uv
      apply unscale u.pos
      simp only [slide,timesComm,switch] at p q ⊢
      exact tri p q
    have ub : le u b := by
      have p := scale b.pos uv
      have q := scale u.pos vb
      apply unscale v.pos
      simp only [slide,timesComm,switch] at p q ⊢
      exact tri p q
    have rev : closeAt n m v u :=
      ⟨fun h => noLt uv (RelationalTail.pos (positive n) h),
       fun h => noLt uv (RelationalTail.pos (positive m) h)⟩
    refine ⟨av,.step ih.2 av vb ?_⟩
    rcases s with l|r
    · exact ⟨u,m,ih.1,ub,l,⟨diag,diag⟩,⟨rev,e⟩⟩
    exact ⟨v,m,av,vb,r,⟨e,rev⟩,⟨diag,diag⟩⟩

theorem locate (ab : le a b) (f : GaugeBalls.Finite a b R n) : Locate a b R n := by
  have c := GaugeAtlas.connected (GaugeFiniteAtlas.compile ab (GaugeBalls.intervals f))
  obtain ⟨v,w,bv⟩ := fill c
  intro x y h
  by_cases g : x.v*b.d < b.v*x.d
  · exact .inl ⟨v,(conn w).2,ltle g bv⟩
  right
  rintro ⟨z,p,t⟩
  have bz := lelt (show le b x from order g) h
  cases p with
  | start => exact noLt ab (ltle bz (weak t))
  | step _ _ zb _ => exact noLt zb (ltle bz (weak t))

theorem criterion (ab : le a b) (c : Charts a b R n) :
    Locate a b R n ↔ GaugeBalls.Finite a b R n :=
  ⟨finite ab c,locate ab⟩
#print axioms locate
#print axioms criterion

theorem cover {G : Value → Value → Prop} (ab : le a b)
    (c : ∀ n, Charts a b R n) (g : ∀ n, Locate a b R n)
    (stable : ∀ x y m, R x m → AdjacentSplice.Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, AdjacentSplice.Sat G x y) :
    GaugeWindow.Cover G a b R :=
  GaugeLast.balls ab (fun n => finite ab (c n) (g n)) stable s

#print axioms cover
end GaugeCompact
