import AffinePullbackComposition
set_option autoImplicit false
namespace AffineCoefficientUniqueness
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open FiniteHornerModulus (eval)
open MovingWindow (atom Near)
open CutAudit (lt)
open WindowSlope (le)
open GaugeBalls (high low)
open RelationalTail (Sep)
open AffinePullbackComposition (shift scale)
open PolynomialAffineDiagonal (integrand)
open PolynomialAffineCompiler (compile step)
variable {u v : Value}

inductive Aligned : List Value → List Value → Prop
  | nil : Aligned [] []
  | cons {u v : Value} {us vs : List Value} : Same u v → Aligned us vs → Aligned (u::us) (v::vs)

private theorem near_self (x : Value) {j : Int} (hj : 0<j) : Near j x x := by
  have e : ¬Sep j x x := fun b=>noLt (refl _) (RelationalTail.pos hj b)
  exact ⟨e,e⟩

private theorem probe {k : Int} (hk : 0<k) :
    ∃ x,0<x.v ∧ Near k (atom 0) x ∧ FiniteIntervalBounds.Bounded 1 x := by
  let O := atom 0
  have t := (GaugeBalls.interval hk).mpr (near_self O hk)
  obtain ⟨x,l,r⟩ := CutHost.dense (CutHost.embed.mpr t.2)
  have ox : lt O x := CutHost.embed.mp l
  have xp : lt x (high O k hk) := CutHost.embed.mp r
  have near := (GaugeBalls.interval hk).mp ⟨TubePatch.smaller t.1 (weak ox),xp⟩
  have bounds := (GaugeBalls.interval (positive 0)).mpr
    (FiniteModulusSum.monotone (positive 0) (show (1:Int)≤k from hk) near)
  have p : 0<x.v := by
    dsimp only [lt,O,atom] at ox
    rw [zeroTimes,timesComm x.v 1,Int.one_mul] at ox
    exact ox
  exact ⟨x,p,⟨near.2,near.1⟩,⟨weak bounds.1,weak bounds.2⟩⟩

private theorem carry_near {x y u v : Value} {j : Int} (e : Same x u) (f : Same y v) (q : Near j x y) :
    Near j u v :=
  ⟨fun p=>q.1 (GaugeReplay.carrySep e.symm f.symm p),fun p=>q.2 (GaugeReplay.carrySep f.symm e.symm p)⟩

theorem limit_zero {cs ds : List Value} (p : ∀ x : Value, 0<x.v → Same (eval x cs) (eval x ds)) :
    Same (eval (atom 0) cs) (eval (atom 0) ds) := by
  apply CanonicalSecant.near_same
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨l,f⟩ := FiniteHornerModulus.continuity (M:=1) (positive 0) cs h
  obtain ⟨r,g⟩ := FiniteHornerModulus.continuity (M:=1) (positive 0) ds h
  have b := FiniteModulusSum.int_sum _ _ l r
  obtain ⟨x,hx,n,bx⟩ := probe (tri l b.1)
  have z : FiniteIntervalBounds.Bounded 1 (atom 0) := FiniteScalarModulus.major_bounds (atom 0) |>.2
  have q := f _ _ z bx (FiniteModulusSum.monotone l b.1 n)
  have t := g _ _ z bx (FiniteModulusSum.monotone r b.2 n)
  exact TubeAtlas.near_join q (carry_near (p x hx).symm rfl ⟨t.2,t.1⟩)

private theorem zero_head (c : Value) (cs : List Value) : Same (eval (atom 0) (c::cs)) c := by
  change Same (add (mul (atom 0) (eval (atom 0) cs)) c) c
  generalize eval (atom 0) cs = w
  dsimp only [Same,add,AdjacentSplice.plus,mul,atom]
  rw [zeroTimes,zeroTimes,comm 0,Int.add_zero,slide]

private theorem cancel_add {x y c : Value} (e : Same (add x c) (add y c)) : Same x y := by
  apply CanonicalSecant.near_same
  intro j hj
  have n := near_self (add y c) hj
  have t := carry_near e.symm rfl n
  exact ⟨fun b=>t.1 ((FamilyFTC.shiftSep _ _ _ _).mpr b),
    fun b=>t.2 ((FamilyFTC.shiftSep _ _ _ _).mpr b)⟩

private theorem cancel_mul {x u v : Value} (h : 0<x.v) (e : Same (mul x u) (mul x v)) : Same u v := by
  have f := mulPos h x.pos
  have ee : (x.v*x.d)*(u.v*v.d)=(x.v*x.d)*(v.v*u.d) := by
    dsimp only [Same,mul] at e
    simp only [timesComm,slide,switch] at e ⊢
    exact e
  exact anti (unscale f (show _≤_ from by rw [ee];exact refl _))
    (unscale f (show _≤_ from by rw [ee];exact refl _))

theorem recover {cs ds : List Value} (n : cs.length=ds.length)
    (p : ∀ x : Value, 0<x.v → Same (eval x cs) (eval x ds)) : Aligned cs ds := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => exact .nil
    | cons c ds => exact False.elim (Nat.noConfusion n)
  | cons c cs ih =>
    cases ds with
    | nil => exact False.elim (Nat.noConfusion n)
    | cons d ds =>
      have e := same_trans (zero_head c cs).symm (same_trans (limit_zero p) (zero_head d ds))
      refine .cons e (ih (Nat.succ.inj n) ?_)
      intro x hx
      have q := p x hx
      change Same (add (mul x (eval x cs)) c) (add (mul x (eval x ds)) d) at q
      exact cancel_mul hx (cancel_add (same_trans q (GaugeReplay.carryAdd rfl e.symm)))

private theorem step_length (r s c : Value) (cs : List Value) : (step r s c cs).length=cs.length+1 := by
  induction cs generalizing c with
  | nil => rfl
  | cons d ds ih =>
    change (step r s (mul s d) ds).length+1=(ds.length+1)+1
    rw [ih]

theorem compile_length (r s : Value) (cs : List Value) : (compile r s cs).length=cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (step r s c (compile r s cs)).length=cs.length+1
    rw [step_length,ih]

private theorem integrand_length (r s : Value) (cs : List Value) : (integrand r s cs).length=cs.length := by
  have m (l : List Value) : (PolynomialIntegralScalar.coefficients s l).length=l.length := by
    induction l with
    | nil => rfl
    | cons c t ih => exact congrArg Nat.succ ih
  unfold integrand
  exact (m _).trans (compile_length r s cs)

theorem compiled_coefficients (r s u v : Value) (cs : List Value) :
    Aligned (compile u v (compile r s cs)) (compile (shift r s u) (scale s v) cs) := by
  apply recover
  · rw [compile_length,compile_length,compile_length]
  · exact fun x _=>AffinePullbackComposition.compile_semantics r s u v x cs

theorem integrand_coefficients (r s u v : Value) (cs : List Value) :
    Aligned (integrand u v (integrand r s cs)) (integrand (shift r s u) (scale s v) cs) := by
  apply recover
  · rw [integrand_length,integrand_length,integrand_length]
  · exact fun x _=>AffinePullbackComposition.integrand_semantics r s u v x cs

#print axioms limit_zero
#print axioms recover
#print axioms compile_length
#print axioms compiled_coefficients
#print axioms integrand_coefficients
end AffineCoefficientUniqueness
