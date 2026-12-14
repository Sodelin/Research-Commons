import ReverseLocal
set_option autoImplicit false
namespace SeamFailure
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (Sat Same)
open ReverseLocal (atPoint)
open ReverseWindow (Cell)

def zero : Value := ⟨0,1,positive 0⟩
def one : Value := ⟨1,1,positive 0⟩
def G (_ y : Value) := y.v=0
def P (t : Value) : Family := fun _ x =>
  (t.v<t.d ∧ x=zero) ∨ (0<t.v ∧ x=one)

private theorem once (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]

private theorem at_zero {n : Nat} {x : Value} :
    Late (atPoint P zero) n x ↔ x=zero := by
  constructor
  · rintro ⟨_,_,t,h,l|r⟩
    · exact l.2
    · change t.v*1=0*t.d at h
      rw [once,zeroTimes] at h
      exact False.elim (noLt (show t.v≤0 by rw [h];exact refl _) r.1)
  · intro e
    exact ⟨n,Nat.le_refl _,zero,rfl,.inl ⟨positive 0,e⟩⟩

private theorem at_one {n : Nat} {x : Value} :
    Late (atPoint P one) n x ↔ x=one := by
  constructor
  · rintro ⟨_,_,t,h,l|r⟩
    · change t.v*1=1*t.d at h
      rw [once,Int.one_mul] at h
      exact False.elim (noLt (show t.d≤t.v by rw [h];exact refl _) l.1)
    · exact r.2
  · intro e
    exact ⟨n,Nat.le_refl _,one,rfl,.inr ⟨positive 0,e⟩⟩

theorem endpoints :
    Supply (atPoint P zero) ∧ Supply (atPoint P one) ∧
    Cauchy (atPoint P zero) ∧ Cauchy (atPoint P one) := by
  refine ⟨fun _ => ⟨_,at_zero.mpr rfl⟩,fun _ => ⟨_,at_one.mpr rfl⟩,?_,?_⟩
  · intro k hk
    refine ⟨0,?_⟩
    intro x y a b e
    rw [at_zero.mp a,at_zero.mp b] at e
    exact noLt (refl _) (pos hk e)
  · intro k hk
    refine ⟨0,?_⟩
    intro x y a b e
    rw [at_one.mp a,at_one.mp b] at e
    exact noLt (refl _) (pos hk e)

private theorem common {D l r : Int} (d : 0<D) (lr : l≤r) (fine : r-l<D) :
    ∃ x, ∀ n, P ⟨l,D,d⟩ n x ∧ P ⟨r,D,d⟩ n x := by
  by_cases h : r<D
  · exact ⟨zero,fun _ => ⟨.inl ⟨weakStrict lr h,rfl⟩,.inl ⟨h,rfl⟩⟩⟩
  have t : 0<l := by
    by_cases p : 0<l
    · exact p
    have u := negOrder (order p)
    rw [Int.neg_zero] at u
    have v := orderJoin (order h) u
    rw [Int.add_zero] at v
    exact False.elim (noLt v fine)
  exact ⟨one,fun _ => ⟨.inr ⟨t,rfl⟩,.inr ⟨tri t lr,rfl⟩⟩⟩

-- Even a single, exactly equal endpoint reading works at every cutoff on
-- every cell of width < 1. The reading may differ on an adjacent cell.
theorem separate (D S : Int) (d : 0<D) (s : 0<S)
    (l r t v j : Int) (lt : l≤t) (tr : t≤r)
    (fine : r-l<D) (g : Sat G ⟨t,D,d⟩ ⟨v,S,s⟩) :
    ∃ x, (∀ n, Late (atPoint P ⟨l,D,d⟩) n x ∧ Late (atPoint P ⟨r,D,d⟩) n x) ∧
      ∀ Q : Int, ∀ q : 0<Q, ∀ u w : Int, Same x ⟨u,Q,q⟩ → Same x ⟨w,Q,q⟩ →
        Cell D S Q j (r-l) v (w-u) := by
  have lr := tri lt tr
  obtain ⟨x,h⟩ := common d lr fine
  refine ⟨x,fun n => ⟨⟨n,Nat.le_refl _,_,rfl,(h n).1⟩,
    ⟨n,Nat.le_refl _,_,rfl,(h n).2⟩⟩,?_⟩
  intro Q q u w a b
  change x.v*Q=u*x.d at a
  change x.v*Q=w*x.d at b
  have e := a.symm.trans b
  rw [timesComm u,timesComm w] at e
  have cancel {a b c : Int} (p : 0<c) (h : c*a=c*b) : a=b :=
    anti (unscale p (by rw [h];exact refl _)) (unscale p (by rw [h];exact refl _))
  obtain ⟨_,z,gv,_,eq⟩ := g
  change z.v*S=v*z.d at eq
  change z.v=0 at gv
  rw [gv,zeroTimes,timesComm v,← Int.mul_zero z.d] at eq
  have m := orderJoin lr (refl (-l))
  rw [inverse] at m
  have f := rightScale (mulPos s q) m
  rw [zeroTimes] at f
  unfold Cell
  rw [cancel z.pos eq.symm,cancel x.pos e,diag,Int.mul_zero,zeroTimes,zeroTimes,diag,Int.mul_zero]
  exact ⟨f,f⟩

def delta := PrimitiveIncrement.difference (atPoint P one) (atPoint P zero)

theorem mismatch : Lower delta zero ∧ ¬Lower (window G zero one) zero := by
  constructor
  · refine ⟨1,positive 0,0,?_⟩
    intro y h
    obtain ⟨u,v,g,j,rfl⟩ := PrimitiveIncrement.late.mp h
    rw [at_zero.mp j,at_one.mp g]
    exact (show RelationalTail.Sep 1 zero (EndpointMotion.add one (OrientedCut.neg zero)) by
      unfold RelationalTail.Sep; decide)
  · have t : WindowSlope.Band G zero one zero zero := by
      intro x y g _ _
      change y.v=0 at g
      change 0*y.d≤y.v*1 ∧ y.v*1≤0*y.d
      rw [g,zeroTimes,zeroTimes];exact ⟨refl _,refl _⟩
    have s : Supply (window G zero one) := supplied
      (WindowSupply.raw (by decide) (fun _ _ _ => ⟨zero,rfl⟩))
    exact fun e => noLt (refl 0) ((WindowSlope.inner t s zero).1 e)

theorem incompatible : ¬ReverseLocal.Local P G zero one := by
  intro h
  obtain ⟨l,r,cl,cr⟩ := endpoints
  have eq := (ReverseLocal.reverse (by unfold WindowSlope.le;decide) h l r cl cr
    (fun _ _ _ => ⟨zero,AdjacentSplice.includes rfl⟩)).2.2 zero
  exact mismatch.2 (eq.1.mpr mismatch.1)

theorem supply_all (x : Value) : Supply (atPoint P x) := by
  intro n
  by_cases t : x.v<x.d
  · exact ⟨zero,n,Nat.le_refl _,x,rfl,.inl ⟨t,rfl⟩⟩
  · exact ⟨one,n,Nat.le_refl _,x,rfl,.inr ⟨tri x.pos (order t),rfl⟩⟩

theorem divergent {x : Value} (l : 0<x.v) (r : x.v<x.d) : ¬Cauchy (atPoint P x) := by
  intro h
  obtain ⟨n,t⟩ := h 1 (positive 0)
  exact t one zero ⟨n,Nat.le_refl _,x,rfl,.inr ⟨l,rfl⟩⟩
    ⟨n,Nat.le_refl _,x,rfl,.inl ⟨r,rfl⟩⟩ (by unfold RelationalTail.Sep zero one; decide)

#print axioms supply_all
#print axioms divergent
#print axioms endpoints
#print axioms separate
#print axioms mismatch
#print axioms incompatible
end SeamFailure
