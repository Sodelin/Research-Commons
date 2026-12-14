import GaugeConnectivity
set_option autoImplicit false
namespace GaugeAtlas
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic GaugeConnectivity
open WindowSlope (le)
open AdjacentSplice (Same Sat)
variable {a b x y z t : Value} {R : Value → Nat → Prop} {n m : Nat} {D U V L H : Int}

def Inside (D L H : Int) (x : Value) :=
  L*x.d < x.v*D ∧ x.v*D < H*x.d

-- Any number of charts is allowed. Only their boundaries and the two
-- outer endpoints must share a lattice; the centers and gauges need not.
def Atlas (a b : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∃ D U V : Int, ∃ d : 0<D, U≤V ∧ Same ⟨U,D,d⟩ a ∧ Same ⟨V,D,d⟩ b ∧
    ∀ x, le a x → le x b → ∃ L H t m, Inside D L H x ∧ le a t ∧ le t b ∧ R t m ∧
      ∀ y, Inside D L H y → Ball n m t y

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

private theorem recode {d : 0<D} (h : Inside D L H ⟨U,D,d⟩)
    (e : Same ⟨U,D,d⟩ y) : Inside D L H y := by
  obtain ⟨p,q⟩ := h
  change U*y.d=y.v*D at e
  unfold Inside
  rw [←e]
  have strict {l r : Int} (w : l*D<r*D) : l*y.d<r*y.d := by
    rw [timesComm _ D,timesComm _ D] at w
    rw [timesComm _ y.d,timesComm _ y.d]
    exact ltScale y.pos (ltUnscale d w)
  exact ⟨strict p,strict q⟩

def half (d : 0<D) (v : Int) : Value :=
  ⟨2*v+1,2*D,mulPos (positive 1) d⟩

private theorem step {d : 0<D} (e : Inside D L H ⟨U,D,d⟩ ∨ Inside D L H ⟨U+1,D,d⟩) :
    Inside D L H (half d U) := by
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
#print axioms step

theorem connected (h : Atlas a b R n) : Connected a b R n := by
  obtain ⟨D,U,V,d,uv,l,r,charts⟩ := h
  obtain ⟨N,w⟩ := Int.le.dest_sub uv
  let f (i : Nat) : Value := ⟨U+Int.ofNat i,D,d⟩
  have left : Same (f 0) a := by
    change (U+0)*a.d=a.v*D
    rw [Int.add_zero]; exact l
  have right : Same (f N) b := by
    change (U+Int.ofNat N)*b.d=b.v*D
    change V-U=Int.ofNat N at w
    rw [←w,comm U,Int.sub_eq_add_neg,asc,comm (-U),inverse,Int.add_zero]
    exact r
  have mono (i j : Nat) (e : i≤j) : le (f i) (f j) :=
    rightScale d (orderJoin (refl _) (cast_le e))
  have lb (i : Nat) : le a (f i) := tr (eqle (show Same a (f 0) from left.symm)) (mono _ _ (Nat.zero_le i))
  have ub (i : Nat) (hi : i≤N) : le (f i) b := tr (mono _ _ hi) (eqle right)
  intro C ca advance
  have aux (i : Nat) (hi : i≤N) : C (f i) := by
    induction i with
    | zero =>
      obtain ⟨L,H,t,m,p,at',tb,rt,g⟩ := charts _ (lb 0) (ub 0 hi)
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
      obtain ⟨L,H,t,m,p,at',tb,rt,g⟩ := charts _ (lb i) (ub i (Nat.le_of_lt hi))
      have cz := advance _ _ (tr zy (ub _ hi))
        ⟨t,m,at',tb,rt,g _ p,g _ (step (U:=v) (.inl p))⟩ (ih (Nat.le_of_lt hi))
      obtain ⟨K,J,s,k,q,as',sb,rs,j⟩ := charts _ (lb (i+1)) (ub _ hi)
      have q' := q
      rw [next] at q'
      exact advance _ _ (ub _ hi) ⟨s,k,as',sb,rs,j _ (step (U:=v) (.inr q')),j _ q⟩ cz
  obtain ⟨L,H,t,m,p,at',tb,rt,g⟩ := charts _ (lb N) (ub N (Nat.le_refl _))
  exact advance _ _ (refl _) ⟨t,m,at',tb,rt,g _ p,g _ (recode p right)⟩ (aux N (Nat.le_refl _))

theorem cover {G : Value → Value → Prop} (ab : le a b) (f : ∀ n, Atlas a b R n)
    (rb : ∃ m, R b m)
    (stable : ∀ x y m, R x m → Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, Sat G x y) :
    GaugeWindow.Cover G a b R :=
  GaugeConnectivity.cover ab (fun n => connected (f n)) rb stable s

#print axioms connected
#print axioms cover
end GaugeAtlas
