import PrimitiveEndpointCauchy
set_option autoImplicit false
namespace LatticeGaugeCheck
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open GaugeConnectivity (Connected Ball)
open WindowSlope (le)
open AdjacentSplice (Same)
open CompactLocalGauge (HasTag)
open LocalGaugeCancellation (Mesh Local)
open MixedMesh (stage)
variable {a b x y z : Value} {D U V L H : Int} {R : Value → Nat → Prop} {n : Nat}
private theorem cast_le {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem tr (h : le x y) (q : le y z) : le x z := by
  have p := scale z.pos h
  have r := scale x.pos q
  apply unscale y.pos
  simp only [slide,timesComm,switch] at p r ⊢
  exact tri p r

private theorem eqle (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e]; exact refl _

private theorem recode {d : 0<D} (h : GaugeAtlas.Inside D L H ⟨U,D,d⟩)
    (e : Same ⟨U,D,d⟩ y) : GaugeAtlas.Inside D L H y := by
  obtain ⟨p,q⟩ := h
  change U*y.d=y.v*D at e
  unfold GaugeAtlas.Inside
  rw [←e]
  have strict {l r : Int} (w : l*D<r*D) : l*y.d<r*y.d := by
    rw [timesComm _ D,timesComm _ D] at w
    rw [timesComm _ y.d,timesComm _ y.d]
    exact ltScale y.pos (ltUnscale d w)
  exact ⟨strict p,strict q⟩

private def half (d : 0<D) (v : Int) : Value :=
  ⟨2*v+1,2*D,mulPos (positive 1) d⟩

private theorem step {d : 0<D} (e : GaugeAtlas.Inside D L H ⟨U,D,d⟩ ∨ GaugeAtlas.Inside D L H ⟨U+1,D,d⟩) :
    GaugeAtlas.Inside D L H (half d U) := by
  have lift {l r : Int} (w : l*D<r*D) : l<r := by
    rw [timesComm _ D,timesComm _ D] at w
    exact ltUnscale d w
  have pair : L≤U ∧ U+1≤H := by
    rcases e with ⟨l,h⟩|⟨l,h⟩
    · exact ⟨weak (lift l),lift h⟩
    · have w : L+1 ≤ U+1 := lift l
      have c := orderJoin w (refl (-1))
      rw [asc,asc U,inverse,Int.add_zero,Int.add_zero] at c
      exact ⟨c,weak (lift h)⟩
  have p : 2*L < 2*U+1 := orderJoin (scale (positive 1) pair.1) (refl 1)
  have q : 2*U+1 < 2*H := by
    have w : 2*(U+1)≤2*H := scale (positive 1) pair.2
    rw [distribute, timesComm 2 1,Int.one_mul] at w
    change 2*U+1+1≤2*H
    rw [asc]
    exact w
  change L*(2*D)<(2*U+1)*D ∧ (2*U+1)*D<H*(2*D)
  rw [←slide,←slide H,timesComm L 2,timesComm H 2,timesComm _ D,timesComm _ D,timesComm _ D]
  exact ⟨ltScale d p,ltScale d q⟩


structure Chart (a b : Value) (R : Value → Nat → Prop) (n : Nat) (D : Int) where
  lo : Int
  hi : Int
  center : Value
  rank : Nat
  left : le a center
  right : le center b
  permitted : R center rank
  sound : ∀ x, GaugeAtlas.Inside D lo hi x → Ball n rank center x

def pointCheck (k : Int) : List (Chart a b R n D) → Bool
  | [] => false
  | c::cs => if c.lo<k ∧ k<c.hi then true else pointCheck k cs

def check (cs : List (Chart a b R n D)) (U : Int) : Nat → Bool
  | 0 => pointCheck (U+Int.ofNat 0) cs
  | N+1 => if pointCheck (U+Int.ofNat (N+1)) cs = true then check cs U N else false

private theorem point_iff (cs : List (Chart a b R n D)) (k : Int) :
    pointCheck k cs = true ↔ ∃ c ∈ cs, c.lo<k ∧ k<c.hi := by
  induction cs with
  | nil =>
    constructor
    · intro h;exact nomatch h
    · rintro ⟨_,h,_⟩;exact nomatch h
  | cons c cs ih =>
    by_cases h : c.lo<k ∧ k<c.hi
    · exact ⟨fun _=>⟨c,.head _,h⟩,fun _=>if_pos h⟩
    change (if c.lo<k ∧ k<c.hi then true else pointCheck k cs)=true ↔ _
    rw [if_neg h]
    exact ih.trans ⟨fun ⟨v,m,p⟩=>⟨v,.tail _ m,p⟩,fun ⟨v,m,p⟩=>by
      cases m with
      | head _ => exact False.elim (h p)
      | tail _ q => exact ⟨v,q,p⟩⟩

theorem check_iff (cs : List (Chart a b R n D)) (U : Int) (N : Nat) :
    check cs U N = true ↔
      ∀ i : Nat, i≤N → ∃ c ∈ cs, c.lo<U+Int.ofNat i ∧ U+Int.ofNat i<c.hi := by
  induction N with
  | zero =>
    exact ⟨fun h i hi=>by rw [Nat.eq_zero_of_le_zero hi];exact (point_iff cs _).mp h,
      fun h=> (point_iff cs _).mpr (h 0 (Nat.le_refl _))⟩
  | succ N ih =>
    constructor
    · intro h i hi
      change (if pointCheck (U+Int.ofNat (N+1)) cs = true then check cs U N else false)=true at h
      by_cases e : pointCheck (U+Int.ofNat (N+1)) cs=true
      · rw [if_pos e] at h
        cases Nat.eq_or_lt_of_le hi with
        | inl q => subst i;exact (point_iff cs _).mp e
        | inr q => exact ih.mp h i (Nat.le_of_lt_succ q)
      rw [if_neg e] at h
      exact nomatch h
    intro h
    have e := (point_iff cs _).mpr (h (N+1) (Nat.le_refl _))
    change (if pointCheck (U+Int.ofNat (N+1)) cs = true then check cs U N else false)=true
    rw [if_pos e]
    exact ih.mpr (fun i hi=>h i (Nat.le_trans hi (Nat.le_succ _)))

theorem connected {U : Int} {N : Nat} (d : 0<D)
    (l : Same ⟨U,D,d⟩ a) (r : Same ⟨U+Int.ofNat N,D,d⟩ b)
    (cs : List (Chart a b R n D)) (h : check cs U N=true) :
    Connected a b R n := by
  have charts (i : Nat) (hi : i≤N) : ∃ L H t m,
      GaugeAtlas.Inside D L H ⟨U+Int.ofNat i,D,d⟩ ∧ le a t ∧ le t b ∧ R t m ∧
      ∀ y, GaugeAtlas.Inside D L H y → Ball n m t y := by
    obtain ⟨c,_,p,q⟩ := (check_iff cs U N).mp h i hi
    have z {a b : Int} (f : a<b) : a*D<b*D := by rw [timesComm a D,timesComm b D];exact ltScale d f
    exact ⟨c.lo,c.hi,c.center,c.rank,⟨z p,z q⟩,c.left,c.right,c.permitted,c.sound⟩
  let f (i : Nat) : Value := ⟨U+Int.ofNat i,D,d⟩
  have left : Same (f 0) a := by
    change (U+0)*a.d=a.v*D
    rw [Int.add_zero]; exact l
  have right : Same (f N) b := by
    change (U+Int.ofNat N)*b.d=b.v*D
    exact r
  have mono (i j : Nat) (e : i≤j) : le (f i) (f j) :=
    rightScale d (orderJoin (refl _) (cast_le e))
  have ub (i : Nat) (hi : i≤N) : le (f i) b := tr (mono _ _ hi) (eqle right)
  intro C ca advance
  have aux (i : Nat) (hi : i≤N) : C (f i) := by
    induction i with
    | zero =>
      obtain ⟨L,H,t,m,p,at',tb,rt,g⟩ := charts 0 hi
      exact advance _ _ (ub 0 hi) ⟨t,m,at',tb,rt,g _ (recode p left),g _ p⟩ ca
    | succ i ih =>
      let v := U + Int.ofNat i
      let z := half d v
      have next : f (i+1) = ⟨v+1,D,d⟩ := by
        change (⟨U+(Int.ofNat i+1),D,d⟩ : Value) = _
        rw [←asc]
      have zy : le z (f (i+1)) := by
        rw [next]
        change (2*v+1)*D≤(v+1)*(2*D)
        rw [←slide (v+1),timesComm _ 2,distribute 2 v 1, timesComm 2 1,Int.one_mul]
        exact rightScale d (orderJoin (refl _) (weak (show (1:Int)<2 from refl _)))
      obtain ⟨L,H,t,m,p,at',tb,rt,g⟩ := charts i (Nat.le_of_lt hi)
      have cz := advance _ _ (tr zy (ub _ hi))
        ⟨t,m,at',tb,rt,g _ p,g _ (step (U:=v) (.inl p))⟩ (ih (Nat.le_of_lt hi))
      obtain ⟨K,J,s,k,q,as',sb,rs,j⟩ := charts (i+1) hi
      have q' := q
      change GaugeAtlas.Inside D K J (f (i+1)) at q'
      rw [next] at q'
      exact advance _ _ (ub _ hi) ⟨s,k,as',sb,rs,j _ (step (U:=v) (.inr q')),j _ q⟩ cz
  obtain ⟨L,H,t,m,p,at',tb,rt,g⟩ := charts N (Nat.le_refl _)
  exact advance _ _ (refl _) ⟨t,m,at',tb,rt,g _ p,g _ (recode p right)⟩ (aux N (Nat.le_refl _))


theorem mesh {G : RationalDensity.Graph} {S : Value → Value → Nat → Prop}
    {U : Int} {N : Nat} (ab : CutAudit.lt a b) (d : 0<D)
    (l : Same ⟨U,D,d⟩ a) (r : Same ⟨U+Int.ofNat N,D,d⟩ b)
    (cs : List (Chart a b (HasTag G S) n D)) (h : check cs U N=true) :
    ∃ v, Mesh G S (stage n) a b v := by
  obtain ⟨v,p,bv⟩ := GaugeConnectivity.fill (connected d l r cs h)
  have vb : le v b := by cases p with
                         | start => exact weak ab
                         | grow _ _ h _ _ => exact h
  have e : Same v b := anti vb bv
  cases CompactLocalGauge.reach_mesh p with
  | inl f =>
    exact False.elim (noLt (refl _) (GaugeReplay.carryLt (AdjacentSplice.same_trans f e) rfl ab))
  | inr f =>
    obtain ⟨w,g⟩ := f
    obtain ⟨u,r,_⟩ := CompactLocalGauge.reanchor g rfl e
    exact ⟨u,r⟩

def CheckedRosters (G : RationalDensity.Graph) (P : Value → Value) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∀ x y, le a x → CutAudit.lt x y → le y b →
    ∃ D U : Int, ∃ N : Nat, ∃ d : 0<D,
      Same ⟨U,D,d⟩ x ∧ Same ⟨U+Int.ofNat N,D,d⟩ y ∧
        ∃ cs : List (Chart x y (HasTag G (Local P a b j)) n D), check cs U N=true

theorem exact {G : RationalDensity.Graph} {P : Value → Value}
    (g : OrdinaryFreeSeam.Integrates G a b) (cert : CheckedRosters G P a b) :
    RationalCancellationTransfer.RationalExact G a b (CompletedPacket.increment P) := by
  apply LocalGaugeCancellation.exact P g
  intro j hj n x y ax xy yb
  obtain ⟨D,U,N,d,l,r,c,h⟩ := cert j hj n x y ax xy yb
  exact mesh xy d l r c h

#print axioms exact
#print axioms check_iff
#print axioms connected
#print axioms mesh
end LatticeGaugeCheck
