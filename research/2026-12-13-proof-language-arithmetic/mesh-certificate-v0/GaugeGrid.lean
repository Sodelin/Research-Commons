import GaugeChain
set_option autoImplicit false
namespace GaugeChain
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open CoordinateStocks ArbitraryTag
open AdjacentSplice (Same Sat)
open WindowSlope (le)
variable {D u v k : Int} {x y a b : Value} {G : Value → Value → Prop}
variable {R : Value → Nat → Prop}

private theorem shift (e : x.v*D=u*x.d) (w : Int) :
    D*(x.v*w)=x.d*w*u := by
  rw [←slide,timesComm D x.v,e,timesComm u x.d,slide,timesComm u w,←slide]

private theorem aligned (d : 0<D) (e : Same x ⟨u,D,d⟩) (f : Same y ⟨v,D,d⟩)
    (h : le x y) : u≤v := by
  have q := scale d h
  rw [shift (x:=x) e,shift (x:=y) f,timesComm y.d x.d] at q
  exact unscale (mulPos x.pos y.pos) q

private theorem short (d : 0<D) (e : Same x ⟨u,D,d⟩) (f : Same y ⟨v,D,d⟩)
    (h : ¬Sep k x y) : k*(v-u)<D := by
  by_cases t : k*(v-u)<D
  · exact t
  apply False.elim
  apply h
  apply unscale d
  rw [switch D k,timesSub,shift (x:=y) f,shift (x:=x) e,
      timesComm y.d x.d,←timesSub,switch k,timesComm D]
  exact scale (mulPos x.pos y.pos) (order t)

private theorem mesh (w : Nat → Int) (d : 0<D) (last : Nat)
    (h : ∀ i, i<last → k*w i<D) :
    ∃ H, k*H<D ∧ ∀ i, i<last → w i≤H := by
  induction last with
  | zero =>
    exact ⟨0,by rw [Int.mul_zero];exact d,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨H,f,u⟩ := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _)))
    by_cases z : H<w n
    · refine ⟨w n,h n (Nat.lt_succ_self _),?_⟩
      intro i hi
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl e => rw [e];exact refl _
      | inr e => exact tri (u i e) (weak z)
    · refine ⟨H,f,?_⟩
      intro i hi
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl e => rw [e];exact order z
      | inr e => exact u i e

-- Retain actual tag choices. Bare Nonempty (Table ...) forgets
-- which tags satisfied the radii, so we use from_readings instead.
private theorem readings (V : Nat → Value → Prop) (last : Nat)
    (s : ∀ i, i<last → ∃ v, V i v) :
    ∃ g : Nat → Value, ∀ i, i<last → V i (g i) := by
  let W := fun (_ : Nat) (_ : Nat) (_ : Value) => True
  have e : Supply (W 0) :=
    fun m => ⟨⟨0,1,positive 0⟩,m,Nat.le_refl _,True.intro⟩
  obtain ⟨f,_,_,t⟩ := ReverseLocal.chain W (fun i _ y => V i y) e last (by
    intro i hi m
    obtain ⟨v,q⟩ := s i hi
    exact ⟨0,fun _ _ => ⟨v,⟨m,Nat.le_refl _,True.intro⟩,q⟩⟩) 0
  exact ⟨fun i => f (i+1),t⟩

theorem cover (c : ∀ n, Chain a b R n)
    (stable : ∀ x y m, R x m → Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, Sat G x y) :
    GaugeWindow.Cover G a b R := by
  intro n
  obtain ⟨x,t,N,l,r,g⟩ := c n
  let d := fun i => (x i).d*(t i).d
  let D := TableSupply.product d (N+1)
  let z := fun i => TableSupply.complement d i (N+1)
  have pd : 0<D := TableSupply.product_pos d _ (fun i => mulPos (x i).pos (t i).pos)
  let f := fun i => (x i).v*((t i).d*z i)
  let u := fun i => (t i).v*((x i).d*z i)
  have ex (i : Nat) (hi : i≤N) : Same (x i) ⟨f i,D,pd⟩ := by
    change (x i).v*D=(x i).v*((t i).d*z i)*(x i).d
    have h : (x i).d*(t i).d*z i=D := TableSupply.factor d i _ (Nat.lt_succ_of_le hi)
    rw [slide,timesComm _ (x i).d,←slide (x i).d,h]
  have et (i : Nat) (hi : i<N) : Same (t i) ⟨u i,D,pd⟩ := by
    change (t i).v*D=(t i).v*((x i).d*z i)*(t i).d
    have h : (x i).d*(t i).d*z i=D := TableSupply.factor d i _ (Nat.lt_succ_of_lt hi)
    rw [slide,timesComm _ (t i).d,←slide (t i).d,timesComm (t i).d,h]
  have inside (i : Nat) (hi : i<N) : f i≤u i ∧ u i≤f (i+1) :=
    ⟨aligned pd (ex _ (Nat.le_of_lt hi)) (et i hi) (g i hi).1,
      aligned pd (et i hi) (ex _ hi) (g i hi).2.1⟩
  let p : Native := ⟨D,pd,N,f,fun i hi => tri (inside i hi).1 (inside i hi).2⟩
  obtain ⟨H,fine,ws⟩ := mesh (fun i => f (i+1)-f i) pd N
    (fun i hi => short pd (ex _ (Nat.le_of_lt hi)) (ex _ hi) (g i hi).2.2.1)
  have grids (i : Nat) (hi : i<N) :
      ∃ m, R ⟨u i,D,pd⟩ m ∧ (Int.ofNat m+1)*(u i-f i)<D ∧
        (Int.ofNat m+1)*(f (i+1)-u i)<D := by
    obtain ⟨m,zr,a',b'⟩ := (g i hi).2.2.2
    exact ⟨m,stable _ _ _ zr (et i hi),
      short pd (ex _ (Nat.le_of_lt hi)) (et i hi) a',short pd (et i hi) (ex _ hi) b'⟩
  obtain ⟨ys,valid⟩ := readings (fun i v => Sat G (TableSupply.tagPoint p u i) v) N
    (by
      intro i hi
      obtain ⟨m,q,_⟩ := grids i hi
      exact s _ m q)
  let A := TableSupply.from_readings (G:=Sat G) p u H ys inside ws valid
    (fun x y z h e => AdjacentSplice.stable ⟨x,y,h,rfl,e⟩)
  refine ⟨p,?_,?_,A,fine,grids⟩
  · rw [←l]
    exact (ex 0 (Nat.zero_le _)).symm
  · rw [←r]
    exact (ex N (Nat.le_refl _)).symm

#print axioms aligned
#print axioms short
#print axioms mesh
#print axioms readings
#print axioms cover
end GaugeChain
