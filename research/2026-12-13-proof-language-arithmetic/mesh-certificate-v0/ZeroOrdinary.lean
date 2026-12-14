import PositiveOrdinary
import BarTransfer
set_option autoImplicit false
namespace ZeroOrdinary
open ModulusZone (Value)
open SignedOrderCore PairArithmetic RelationalTail
open AdjacentSplice (Sat Same same_trans)
open ReverseLocal (atPoint)
open WindowAddition (window left right)
open WindowSlope (le)
open CoordinateStocks (Native)
open GaugeOrdinary (Conclusion)
variable {a b z : Value} {P : Value → Family} {G : Value → Value → Prop} {n : Nat}

private theorem move (e : Same a b) (t : Late (atPoint P a) n z) :
    Late (atPoint P b) n z := by
  obtain ⟨i,ni,u,f,h⟩ := t
  exact ⟨i,ni,u,same_trans f e,h⟩

-- Every cell in a weakly ordered grid on a collapsed interval has zero width.
-- No bound, continuity, or even non-emptiness of G is needed.
theorem reading (e : Same a b) (t : window G a b n z) : z.v=0 := by
  obtain ⟨p,l,r,A,_,rfl⟩ := t
  have q := same_trans (same_trans l e) (show Same b (right p) from r.symm)
  change p.node 0*p.stock=p.node p.last*p.stock at q
  rw [timesComm _ p.stock,timesComm _ p.stock] at q
  have eq : p.node 0=p.node p.last := anti
    (unscale p.stockPos (by rw [q];exact refl _)) (unscale p.stockPos (by rw [q];exact refl _))
  have mono {i j : Nat} (u : i≤j) (v : j≤p.last) : p.node i≤p.node j := by
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero u];exact refl _
    | succ j ih =>
      cases Nat.eq_or_lt_of_le u with
      | inl f => rw [f];exact refl _
      | inr f => exact tri (ih (Nat.le_of_lt_succ f) (Nat.le_of_lt v)) (p.ordered _ v)
  have same (i : Nat) (h : i≤p.last) : p.node i=p.node 0 :=
    anti (by rw [eq];exact mono h (Nat.le_refl _)) (mono (Nat.zero_le _) h)
  have aux (i : Nat) (h : i≤p.last) :
      OverlayGeometry.roll (fun j => (p.node (j+1)-p.node j)*A.val j) i=0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [OverlayGeometry.roll,ih (Nat.le_of_lt h),same _ h,same _ (Nat.le_of_lt h),
        diag,zeroTimes,Int.add_zero]
  exact aux _ (Nat.le_refl _)

theorem empty (e : Same a b) : Supply (GaugeWindow.gauge P G a b) := by
  let p : Native := ⟨a.d,a.pos,0,fun _ => a.v,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  let A : ArbitraryTag.Table (Sat G) p :=
    ⟨1,positive 0,0,fun _ => a.v,fun _ => 0,fun i h => False.elim (Nat.not_lt_zero i h),
      fun i h => False.elim (Nat.not_lt_zero i h),fun i h => False.elim (Nat.not_lt_zero i h)⟩
  intro i
  refine ⟨_,i,Nat.le_refl _,p,rfl,e,A,fun j h => False.elim (Nat.not_lt_zero j h),?_,rfl⟩
  change (Int.ofNat i+1)*0<a.d
  rw [Int.mul_zero]
  exact a.pos

theorem cauchy (e : Same a b) : Cauchy (window G a b) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro x y ⟨_,_,u⟩ ⟨_,_,v⟩ bad
  have t := RelationalTail.pos hk bad
  rw [reading e u,reading e v,zeroTimes,zeroTimes] at t
  exact noLt (refl _) t

theorem zero (e : Same a b) (s : Supply (atPoint P a)) (c : Cauchy (atPoint P a)) :
    Conclusion P G a b := by
  have ab : le a b := by unfold le;rw [show a.v*b.d=b.v*a.d from e];exact refl _
  have t : Supply (atPoint P b) := fun i => let ⟨x,t⟩ := s i; ⟨x,move e t⟩
  have cb : Cauchy (atPoint P b) := by
    intro k hk
    obtain ⟨m,g⟩ := c k hk
    exact ⟨m,fun _ _ u v => g _ _ (move (show Same b a from e.symm) u)
      (move (show Same b a from e.symm) v)⟩
  exact GaugeOrdinary.of_hit ab s t c cb (empty e) (cauchy e)

-- Testing upper bounds only at 1/k already forces consistency of the
-- primitive node. The two endpoint readings are independent, not copied.
theorem necessary (e : Same a b) (h : Conclusion P G a b) : Cauchy (atPoint P a) := by
  intro k hk
  let u : Value := ⟨1,k,hk⟩
  have bound : Upper (window G a b) u := by
    refine ⟨k,hk,0,?_⟩
    rintro z ⟨_,_,t⟩
    change z.d*k≤k*(1*z.d-z.v*k)
    rw [reading e t,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,Int.one_mul,timesComm]
    exact refl _
  obtain ⟨j,hj,m,f⟩ := (h.2.2 u).2.mp bound
  refine ⟨m,?_⟩
  intro x y hx hy bad
  have v := RelationalTail.pos hj (f _ (PrimitiveIncrement.late.mpr ⟨x,y,move e hx,hy,rfl⟩))
  change (x.v*y.d + -y.v*x.d)*k < 1*(x.d*y.d) at v
  rw [timesComm (-y.v),timesNeg,timesComm x.d y.v,←Int.sub_eq_add_neg,timesComm _ k,
    Int.one_mul,timesComm x.d y.d] at v
  exact noLt bad v

theorem criterion (e : Same a b) (s : Supply (atPoint P a)) :
    Conclusion P G a b ↔ Cauchy (atPoint P a) :=
  ⟨necessary e,zero e s⟩

theorem ordinary (ab : le a b) (dense : DenseGauge.Dense G a b)
    (h : PositiveAnchor.Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (bar : CutAudit.lt a b → GaugeBar.Bar a b) :
    Conclusion P G a b := by
  by_cases lt : a.v*b.d<b.v*a.d
  · exact PositiveOrdinary.ordinary lt dense h s (fun x y _ _ _ => BarTransfer.transfer lt (bar lt) x y)
  exact zero (anti ab (order lt)) (s a (refl _) ab) (PositiveOrdinary.primitive h (refl _) ab)

#print axioms reading
#print axioms empty
#print axioms cauchy
#print axioms zero
#print axioms necessary
#print axioms criterion
#print axioms ordinary
end ZeroOrdinary
