import NamedSecant
set_option autoImplicit false
namespace RateMarkov
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open NamedGraph (constant Agree)
open AnchoredMean (Up)
open SignedQuotient (rate Apart)
open MovingWindow (Near atom)
variable {X Y F G : Family} {P : Nat → Prop} {i j n : Nat} {k : Int} {x y : Value}

theorem apart (sx : Supply X) (sy : Supply Y) (u : Up X Y ∨ Up Y X) : Apart X Y := by
  rcases u with ⟨k,hk,n,f⟩|⟨k,hk,n,f⟩ <;> refine ⟨k,hk,?_⟩ <;> rintro ⟨m,g⟩ <;>
    obtain ⟨x,hx⟩ := sx (n+m) <;> obtain ⟨y,hy⟩ := sy (n+m)
  · exact (g _ _ (lower_cutoff (Nat.le_add_left _ _) hx) (lower_cutoff (Nat.le_add_left _ _) hy)).1
      (f _ _ (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) hy))
  exact (g _ _ (lower_cutoff (Nat.le_add_left _ _) hx) (lower_cutoff (Nat.le_add_left _ _) hy)).2
    (f _ _ (lower_cutoff (Nat.le_add_right _ _) hy) (lower_cutoff (Nat.le_add_right _ _) hx))

theorem negation (sx : Supply X) (cx : Cauchy X) (sy : Supply Y) (cy : Cauchy Y) :
    (¬Agree X Y) ↔ ¬¬Apart X Y := by
  constructor
  · intro d h
    exact d ⟨PositiveComparison.closed cx cy (fun e => h (apart sx sy (.inr e))),
      PositiveComparison.closed cy cx (fun e => h (apart sx sy (.inl e)))⟩
  intro h d
  apply h
  rintro ⟨k,hk,f⟩
  exact f (NamedContinuity.close_of_agree d hk)

theorem negative_result (sx : Supply X) (cx : Cauchy X) (sy : Supply Y) (cy : Cauchy Y)
    (sf : Supply F) (cf : Cauchy F) (sg : Supply G) (cg : Cauchy G) (h : ¬Agree X Y) :
    ¬¬(Supply (rate X F Y G) ∧ Cauchy (rate X F Y G)) :=
  fun bad => (negation sx cx sy cy).mp h
    (fun e => bad (NamedSecant.quotient sx cx sf cf sy cy sg cg e))

def quiet (P : Nat → Prop) (n : Nat) := ∀ i, i<n → ¬P i
def first (P : Nat → Prop) (n : Nat) := P n ∧ quiet P n

private theorem first_unique (a : first P i) (b : first P j) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun e => a.2 j e b.1))
    (Nat.le_of_not_gt (fun e => b.2 i e a.1))

private theorem test (d : ∀ i, P i ∨ ¬P i) (n : Nat) :
    quiet P n ∨ ∃ j, j<n ∧ first P j := by
  induction n with
  | zero => exact .inl (fun i h => False.elim (Nat.not_lt_zero i h))
  | succ n ih =>
    rcases ih with q|⟨j,h,t⟩
    · rcases d n with e|e
      · exact .inr ⟨n,Nat.lt_succ_self _,e,q⟩
      apply Or.inl
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
      · exact e
      exact q i l
    exact .inr ⟨j,Nat.lt_succ_of_lt h,t⟩

def zero := atom 0
def unit (j : Nat) : Value := ⟨1,Int.ofNat (j+1),positive j⟩

/-- A stream which outputs zero until the first positive event and then
    stays at its reciprocal index. No unbounded search or choice. -/
def signal (P : Nat → Prop) : Family := fun n x =>
  (quiet P n ∧ x=zero) ∨ ∃ j, j<n ∧ first P j ∧ x=unit j

theorem supply (d : ∀ i, P i ∨ ¬P i) : Supply (signal P) := by
  intro n
  rcases test d n with e|⟨j,h,t⟩
  · exact ⟨zero,n,Nat.le_refl _,.inl ⟨e,rfl⟩⟩
  exact ⟨unit j,n,Nat.le_refl _,.inr ⟨j,h,t,rfl⟩⟩

private theorem castLe (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem noGap (h : Int.ofNat (i+1) < Int.ofNat (j+1)) :
    ¬Sep (Int.ofNat (i+1)) zero (unit j) := by
  intro e
  dsimp only [RelationalTail.Sep,zero,atom,unit] at e
  rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
    timesComm _ 1,Int.one_mul] at e
  exact noLt e h

private theorem near (h : Late (signal P) (i+1) x) (g : Late (signal P) (i+1) y) :
    ¬Sep (Int.ofNat (i+1)) x y := by
  rintro e
  obtain ⟨a,r,⟨q,rfl⟩|⟨u,_,f,rfl⟩⟩ := h
  · obtain ⟨b,s,⟨_,rfl⟩|⟨v,_,t,rfl⟩⟩ := g
    · exact noLt (refl _) (RelationalTail.pos (positive i) e)
    have w := Nat.le_trans r (Nat.le_of_not_gt (fun f => q v f t.1))
    exact noGap (i:=i) (j:=v) (castLe (Nat.succ_le_succ w)) e
  obtain ⟨b,s,⟨_,rfl⟩|⟨v,_,t,rfl⟩⟩ := g
  · have w := RelationalTail.pos (positive i) e
    dsimp only [unit,zero,atom] at w
    rw [Int.one_mul,zeroTimes] at w
    exact noLt (weak (positive 0)) w
  have p := first_unique f t
  subst v
  exact noLt (refl _) (RelationalTail.pos (positive i) e)

theorem cauchy (P : Nat → Prop) : Cauchy (signal P) := by
  intro k hk
  obtain ⟨i,rfl⟩ := oneRep hk
  exact ⟨i+1,fun _ _ h g => near g h⟩

#print axioms apart
#print axioms negation
#print axioms negative_result
#print axioms supply
#print axioms cauchy

def base := constant zero

theorem present : Supply base := fun n => ⟨zero,n,Nat.le_refl _,rfl⟩

theorem fixed : Cauchy base := by
  intro k hk
  refine ⟨0,?_⟩
  rintro x y ⟨_,_,h⟩ ⟨_,_,g⟩ e
  change x=zero at h
  change y=zero at g
  subst x y
  exact noLt (refl _) (RelationalTail.pos hk e)

theorem event (d : ∀ i, P i ∨ ¬P i) (e : ∃ j, P j) : Apart base (signal P) := by
  obtain ⟨j,u⟩ := e
  obtain ⟨i,_,t⟩ := (test d (j+1)).resolve_left (fun bad => bad j (Nat.lt_succ_self j) u)
  apply apart present (supply d)
  apply Or.inl
  refine ⟨_,positive i,i+1,?_⟩
  rintro x y ⟨_,_,h⟩ ⟨m,v,⟨q,_⟩|⟨n,_,f,rfl⟩⟩
  · exact False.elim (q i v t.1)
  change x=zero at h
  subst x
  have r := first_unique f t
  subst n
  dsimp only [RelationalTail.Sep,zero,atom,unit]
  rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
    timesComm _ 1,Int.one_mul]
  exact refl _

theorem recover (s : Supply (rate base F (signal P) G)) : ∃ i, P i := by
  obtain ⟨z,h⟩ := s 0
  obtain ⟨x,_,y,_,⟨_,_,a⟩,_,⟨_,_,⟨_,b⟩|⟨i,_,f,_⟩⟩,_,ne,_⟩ := SignedQuotient.late.mp h
  · change x=zero at a
    subst x y
    exact False.elim (ne rfl)
  exact ⟨i,f.1⟩

theorem signal_test (d : ∀ i, P i ∨ ¬P i) :
    Supply (rate base base (signal P) base) ↔ ∃ i, P i :=
  ⟨recover,fun h => (NamedSecant.quotient present fixed present fixed
    (supply d) (cauchy P) present fixed (event d h)).1⟩

def Markov := ∀ P : Nat → Prop, (∀ n, P n ∨ ¬P n) → (¬¬∃ n, P n) → ∃ n, P n

/-- Even recovery of a single arbitrarily late zero-slope sample under
    mere non-agreement for the signal family is precisely Markov. -/
theorem exact_cost : Markov ↔
    ∀ P : Nat → Prop, (∀ n, P n ∨ ¬P n) → ¬Agree base (signal P) →
      Supply (rate base base (signal P) base) := by
  constructor
  · intro mp Q d neq
    apply (signal_test d).mpr
    apply mp Q d
    intro never
    have h : ∀ n y, Late (signal Q) n y → y=zero := by
      rintro _ _ ⟨_,_,⟨_,r⟩|⟨j,_,t,_⟩⟩
      · exact r
      exact False.elim (never ⟨j,t.1⟩)
    apply neq
    constructor <;> intro k hk <;> obtain ⟨n,f⟩ := fixed k hk
    · exact ⟨n,fun x y hx hy => f x y hx ⟨n,Nat.le_refl _,h n y hy⟩⟩
    exact ⟨n,fun x y hx hy => f x y ⟨n,Nat.le_refl _,h n x hx⟩ hy⟩
  intro u Q d nn
  apply recover (F:=base) (G:=base)
  apply u Q d
  apply (negation present fixed (supply d) (cauchy Q)).mpr
  exact fun bad => nn (fun e => bad (event d e))

theorem universal_cost (u : ∀ A B, Supply A → Cauchy A → Supply B → Cauchy B →
    ¬Agree A B → Supply (rate A base B base)) : Markov :=
  exact_cost.mpr (fun Q d => u _ _ present fixed (supply d) (cauchy Q))

#print axioms present
#print axioms fixed
#print axioms event
#print axioms recover
#print axioms signal_test
#print axioms exact_cost
#print axioms universal_cost
end RateMarkov
