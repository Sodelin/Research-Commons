import GaugeGrid
set_option autoImplicit false
namespace GaugeFront
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic GaugeChain
open WindowSlope (le)
variable {a b x y z u v t : Value} {R : Value → Nat → Prop} {n m k : Nat}

def closeAt (n m : Nat) (x y : Value) :=
  (¬Sep (Int.ofNat n+1) x y) ∧ ¬Sep (Int.ofNat m+1) x y

def Front (a b : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∀ C : Value → Prop, C a → (∀ x y, le x y → C y → C x) →
    C b ∨ ∃ x t y m, C x ∧ ¬C y ∧ le a x ∧ le x t ∧ le t y ∧ le y b ∧
      R t m ∧ closeAt n m x t ∧ closeAt n m t y

inductive Reach (a b : Value) (R : Value → Nat → Prop) (n : Nat) : Value → Prop where
  | start : Reach a b R n a
  | grow {x y : Value} {m : Nat} : Reach a b R n x → le x y → le y b → closeAt n m x y →
      (R x m ∨ R y m) → Reach a b R n y

private theorem tr (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

private theorem cmp (x y : Value) : le x y ∨ le y x := by
  by_cases h : x.v*y.d<y.v*x.d
  · exact .inl (weak h)
  exact .inr (order h)

private theorem sl {i : Int} (hi : 0<i) (xy : le x y) (s : Sep i y z) : Sep i x z := by
  have p := scale x.pos s
  have q := scale (mulPos hi z.pos) xy
  unfold RelationalTail.Sep
  apply unscale y.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin (refl _) (negOrder q))

private theorem sr {i : Int} (hi : 0<i) (yz : le y z) (s : Sep i x y) : Sep i x z := by
  have p := scale z.pos s
  have q := scale (mulPos hi x.pos) yz
  unfold RelationalTail.Sep
  apply unscale y.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin q (refl _))

private theorem shrink (c : closeAt n m x y) (p : le x u) (q : le v y) :
    closeAt n m u v :=
  ⟨fun h => c.1 (sl (positive n) p (sr (positive n) q h)),
    fun h => c.2 (sl (positive m) p (sr (positive m) q h))⟩

private theorem relax (c : closeAt n m x y) (p : Int.ofNat k+1≤Int.ofNat m+1) :
    closeAt n k x y :=
  ⟨c.1,fun h => c.2 (tri h (rightScale ((gap _ _).mp (RelationalTail.pos (positive k) h)) p))⟩

private theorem self (h : le y x) : closeAt n m x y :=
  ⟨fun q => noLt h (RelationalTail.pos (positive n) q),
   fun q => noLt h (RelationalTail.pos (positive m) q)⟩

def Past (a b : Value) (R : Value → Nat → Prop) (n : Nat) (x : Value) :=
  ∃ y, Reach a b R n y ∧ le x y

theorem spill (e : Reach a b R n v) (at' : le a t) (ty : le t y) (yb : le y b)
    (h : R t m) (q : closeAt n m t y) (tv : le t v) : Past a b R n y := by
  induction e with
  | start =>
    have r := Reach.grow (a:=a) (n:=n) .start at' (tr ty yb) (self tv) (.inr h)
    exact ⟨_,.grow r ty yb q (.inl h),refl _⟩
  | @grow u v k e uv vb c g ih =>
    rcases cmp y v with yv|vy
    · exact ⟨_,.grow e uv vb c g,yv⟩
    rcases cmp t u with tu|ut
    · exact ih tu
    have left (d : closeAt n m u t) : Past a b R n y :=
      ⟨_,.grow (.grow e ut (tr ty yb) d (.inr h)) ty yb q (.inl h),refl _⟩
    have b' : closeAt n k u t := shrink c (refl _) tv
    rcases g with hu|hv
    · exact ⟨_,.grow (.grow e ut (tr ty yb) b' (.inl hu)) ty yb q (.inl h),refl _⟩
    by_cases ord : Int.ofNat m+1<Int.ofNat k+1
    · exact left (relax b' (weak ord))
    exact ⟨_,.grow (.grow e uv vb c (.inr hv)) vy yb
      (relax (shrink q tv (refl _)) (order ord)) (.inl hv),refl _⟩
#print axioms spill

theorem advance (f : Front a b R n) : Past a b R n b := by
  rcases f (Past a b R n) ⟨_,.start,refl _⟩
    (fun _ _ ij ⟨z,e,s⟩ => ⟨z,e,tr ij s⟩) with p|⟨x,t,y,m,⟨v,e,xv⟩,bad,ax,xt,ty,yb,h,l,r⟩
  · exact p
  apply False.elim
  apply bad
  rcases cmp t v with tv|vt
  · exact spill e (tr ax xt) ty yb h r tv
  have st := Reach.grow e vt (tr ty yb) (shrink l xv (refl _)) (.inr h)
  exact ⟨_,.grow st ty yb r (.inl h),refl _⟩

private theorem extend (c : Chain a x R n) (h : le x t) (g : le t y)
    (e : ¬Sep (Int.ofNat n+1) x y) (r : R t m)
    (l : ¬Sep (Int.ofNat m+1) x t) (u : ¬Sep (Int.ofNat m+1) t y) :
    Chain a y R n := by
  obtain ⟨p,q,N,f,b,z⟩ := c
  refine ⟨fun i => if i ≤ N then p i else y, fun i => if i<N then q i else t,
    N+1, (if_pos (Nat.zero_le _)).trans f,if_neg (Nat.not_succ_le_self _),?_⟩
  intro i hi
  dsimp only
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|d
  · rw [if_pos (Nat.le_refl _),if_neg (Nat.lt_irrefl _),
      if_neg (Nat.not_succ_le_self _),b]
    exact ⟨h,g,e,m,r,l,u⟩
  rw [if_pos (Nat.le_of_lt d),if_pos d,if_pos (show i+1≤N from d)]
  exact z i d

theorem realizable (h : Reach a b R n v) : Chain a v R n := by
  induction h with
  | start => exact ⟨fun _ => a,fun _ => a,0,rfl,rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | @grow u v m _ uv _ c g ih =>
    rcases g with hu|hv
    · exact extend ih (refl _) uv c.1 hu (self (n:=n) (m:=m) (refl _)).2 c.2
    exact extend ih uv (refl _) c.1 hv c.2 (self (n:=n) (m:=m) (refl _)).2

theorem chain (ab : le a b) (f : Front a b R n) (rb : ∃ m, R b m) :
    Chain a b R n := by
  obtain ⟨v,e,bv⟩ := advance f
  obtain ⟨m,rm⟩ := rb
  have vb : le v b := by cases e with
                          | start => exact ab
                          | grow _ _ vb _ _ => exact vb
  exact realizable (.grow e vb (refl _) (self bv) (.inr rm))

theorem cover {G : Value → Value → Prop} (ab : le a b) (f : ∀ n, Front a b R n)
    (rb : ∃ m, R b m)
    (stable : ∀ x y m, R x m → AdjacentSplice.Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, AdjacentSplice.Sat G x y) :
    GaugeWindow.Cover G a b R :=
  GaugeChain.cover (fun n => chain ab (f n) rb) stable s

#print axioms advance
#print axioms realizable
#print axioms chain
#print axioms cover
end GaugeFront
