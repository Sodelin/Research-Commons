import PolynomialChartSubstitution1725
set_option autoImplicit false
namespace NonnegativePolynomialChart
open ModulusZone (Value)
open MovingWindow (atom Near)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open EndpointMotion (add)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open Spike.Stack (both transV symV)
open UnitPowerModulus (power)
open CofinalChart (Chart)
open PolynomialWidth (Term eval deriv)
abbrev z : Value := atom 0
abbrev o : Value := atom 1
abbrev InBand (x : Value) := le z x ∧ le x o

def Weak (f : Value→Value) : Prop :=
  (∀ x y, le z x → le x y → le y o → le (f x) (f y)) ∧
  (∀ j : Int, 0<j → ∃ k : Int, 0<k ∧ ∀ x y, InBand x → InBand y → Near k x y → Near j (f x) (f y))

def Inv (f : Value→Value) (j k : Int) : Prop :=
  ∀ x y, le z x → le y o → Sep j x y → Sep k (f x) (f y)

private theorem scalar_order {c x y : Value} (p : 0≤c.v) (h : le x y) :
    le (mul x c) (mul y c) := by
  by_cases q : 0<c.v
  · have T := scale (mulPos q c.pos) h
    dsimp only [le,mul] at T ⊢
    simp only [slide,timesComm,switch] at T ⊢
    exact T
  have e := anti (order q) p
  dsimp only [le,mul] at *
  rw [e,timesComm _ 0,zeroTimes,zeroTimes,timesComm _ 0,zeroTimes,zeroTimes]
  exact refl _

/-- Positive rational scaling preserves actual separation with a stock
    denominator rank reserve. The numerator is a positive integer, so
    the same reserve works without finding a reduced spelling. -/
theorem scalar_inverse {c x y : Value} {j : Int} (h : 0<j) (p : 0<c.v) (e : Sep j x y) :
    Sep (j*c.d) (mul x c) (mul y c) := by
  let P := y.v*x.d-x.v*y.d
  let Q := c.v*c.d
  have D : 0<P := (gap _ _).mp (RelationalTail.pos h e)
  have K : 0<Q := mulPos p c.pos
  have H := scale (mulPos c.pos c.pos) e
  have C : j*P≤(j*P)*c.v := by
    have V := scale (mulPos h D) (show 1≤c.v from p)
    rwa [timesComm _ 1,Int.one_mul] at V
  have T := tri H (scale (mulPos c.pos c.pos) C)
  change (x.d*c.d)*(y.d*c.d)≤(j*c.d)*((y.v*c.v)*(x.d*c.d)-(x.v*c.v)*(y.d*c.d))
  rw [Spike.Stack.mix y.v c.v x.d c.d,Spike.Stack.mix x.v c.v y.d c.d,←subTimes]
  dsimp only [P,Q] at T
  conv at T => lhs; simp only [slide,timesComm,switch]
  conv at T => rhs; simp only [slide,timesComm,switch]
  conv => lhs; simp only [slide,timesComm,switch]
  conv => rhs; simp only [slide,timesComm,switch]
  exact T

theorem weak_scale {f : Value→Value} (w : Weak f) (c : Value) (hc : 0≤c.v) :
    Weak (fun x=>mul (f x) c) := by
  refine ⟨fun x y l p r=>scalar_order hc (w.1 x y l p r),?_⟩
  intro j h
  let M := FiniteScalarModulus.major c
  have pos := (FiniteScalarModulus.major_bounds c).1
  obtain ⟨k,hk,K⟩ := w.2 (j*M) (mulPos h pos)
  exact ⟨k,hk,fun x y a b p=>FiniteScalarModulus.explicit_scalar c j h (K x y a b p)⟩

theorem weak_add {f g : Value→Value} (F : Weak f) (G : Weak g) : Weak fun x=>add (f x) (g x) := by
  refine ⟨fun x y l p r=>both (F.1 x y l p r) (G.1 x y l p r),?_⟩
  intro j h
  have J := mulPos (positive 1) h
  obtain ⟨k,hk,K⟩ := F.2 _ J
  obtain ⟨i,hi,I⟩ := G.2 _ J
  exact ⟨k+i,tri hk (FiniteModulusSum.int_sum _ _ hk hi).1,
    fun x y a b n=>FiniteModulusSum.sum f g InBand hk hi K I a b n⟩

theorem add_inv_left {f g : Value→Value} {j k : Int} (hj : 0<j) (hk : 0<k)
    (F : Inv f j k) (G : Weak g) : Inv (fun x=>add (f x) (g x)) j k := by
  intro x y a b e
  exact CutMesh.right hk (Spike.Stack.monotone _ (G.1 x y a (weak (RelationalTail.pos hj e)) b))
    ((FamilyFTC.shiftSep _ _ _ _).mpr (F x y a b e))

theorem add_inv_right {f g : Value→Value} {j k : Int} (hj : 0<j) (hk : 0<k)
    (F : Weak f) (G : Inv g j k) : Inv (fun x=>add (f x) (g x)) j k := by
  intro x y a b e
  change Sep k (add (f x) (g x)) (add (f y) (g y))
  rw [symV (f x),symV (f y)]
  exact add_inv_left hj hk G F x y a b e

private theorem weak_id : Weak (fun x=>x) :=
  ⟨fun _ _ _ p _=>p,fun j h=>⟨j,h,fun _ _ _ _ p=>p⟩⟩

private theorem weak_const (c : Value) : Weak (fun _=>c) :=
  ⟨fun _ _ _ _ _=>refl _,fun j h=>⟨j,h,fun _ _ _ _ _=>
    ⟨fun e=>noLt (refl _) (RelationalTail.pos h e),fun e=>noLt (refl _) (RelationalTail.pos h e)⟩⟩⟩

private theorem weak_power (n : Nat) : Weak (power (n+1)) :=
  ⟨(UnitPowerModulus.chart n).weak_order,fun _ h=>CofinalChart.upper (UnitPowerModulus.chart n) h⟩

def Nonnegative (l : List Term) : Prop := ∀ p, p ∈ l → 0≤p.coeff.v

def Active (A : Value) (l : List Term) : Prop := 0<A.v ∨ ∃ p, p ∈ l ∧ 0<p.coeff.v

theorem weak_eval (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l) :
    Weak (eval C A l) := by
  induction l with
  | nil => exact weak_add (weak_scale weak_id A hA) (weak_const C)
  | cons p ps ih =>
    exact weak_add (weak_scale (weak_power (p.offset+1)) p.coeff (H p (.head ps)))
      (ih (fun r m=>H r (.tail p m)))

theorem active_linear (C A : Value) (l : List Term) (h : 0<A.v) (H : Nonnegative l)
    {j : Int} (hj : 0<j) : Inv (eval C A l) j (j*A.d) := by
  have hk := mulPos hj A.pos
  induction l with
  | nil =>
    exact add_inv_left hj hk (fun _ _ _ _ e=>scalar_inverse hj h e) (weak_const C)
  | cons p ps ih =>
    exact add_inv_right hj hk (weak_scale (weak_power (p.offset+1)) p.coeff (H p (.head ps)))
      (ih (fun r m=>H r (.tail p m)))

theorem active_term (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    (p : Term) (hp : p ∈ l) (pos : 0<p.coeff.v) {j : Int} (hj : 0<j) :
    Inv (eval C A l) j (j^(p.offset+2)*p.coeff.d) := by
  have hj' := UnitPowerModulus.ipow_pos hj (p.offset+2)
  have hk := mulPos hj' p.coeff.pos
  induction l with
  | nil => cases hp
  | cons q qs ih =>
    cases hp with
    | head =>
      exact add_inv_left hj hk
        (fun x y hx _ e=>scalar_inverse hj' pos (UnitPowerModulus.inverse_rank (p.offset+1) hj hx e))
        (weak_eval C A qs hA (fun r m=>H r (.tail p m)))
    | tail _ hq =>
      exact add_inv_right hj hk (weak_scale (weak_power (q.offset+1)) q.coeff (H q (.head qs)))
        (ih (fun r m=>H r (.tail q m)) hq)

def InverseRank (A : Value) (l : List Term) : Int → Int → Prop :=
  fun j k => (0<A.v ∧ k=j*A.d) ∨ ∃ p, p ∈ l ∧ 0<p.coeff.v ∧ k=j^(p.offset+2)*p.coeff.d

theorem witnessed (A : Value) (l : List Term) (act : Active A l) (j : Int) :
    ∃ k, InverseRank A l j k := by
  rcases act with A'|⟨p,hp,pos⟩
  · exact ⟨_,.inl ⟨A',rfl⟩⟩
  · exact ⟨_,.inr ⟨p,hp,pos,rfl⟩⟩

theorem rank_correct (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    {j k : Int} (hj : 0<j) (r : InverseRank A l j k) : 0<k ∧ Inv (eval C A l) j k := by
  rcases r with ⟨h,rfl⟩|⟨p,hp,h,rfl⟩
  · exact ⟨mulPos hj A.pos,active_linear C A l h H hj⟩
  · exact ⟨mulPos (UnitPowerModulus.ipow_pos hj _) p.coeff.pos,active_term C A l hA H p hp h hj⟩

theorem chart_of_weak {f : Value→Value} (F : Weak f)
    (I : ∀ j: Int, 0<j → ∃ k,0<k ∧ Inv f j k) : Chart f z o := by
  refine ⟨weak (show (0:Int)<1 from positive 0),F.1,?_,?_,?_⟩
  · intro x y a p b
    obtain ⟨k,hk,K⟩ := I (x.d*y.d) (mulPos x.pos y.pos)
    exact RelationalTail.pos hk (K x y a b (AffineTiltFTC.strict_sep p))
  · intro j hj
    obtain ⟨k,hk,K⟩ := F.2 j hj
    refine ⟨k,hk,?_⟩
    intro x y x0 xy y1 h
    apply order
    intro bad
    have n : Near k x y := ⟨fun p=>noLt p bad,fun s=>noLt (weak xy) (RelationalTail.pos hk s)⟩
    exact (K x y ⟨x0,transV (weak xy) y1⟩ ⟨transV x0 (weak xy),y1⟩ n).1 h
  exact I

def chart (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l) (act : Active A l) :
    Chart (eval C A l) z o :=
  chart_of_weak (weak_eval C A l hA H) (fun j hj=>by
    obtain ⟨k,h⟩ := witnessed A l act j
    exact ⟨k,rank_correct C A l hA H hj h⟩)

#print axioms scalar_inverse
#print axioms weak_eval
#print axioms active_linear
#print axioms active_term
#print axioms rank_correct
#print axioms chart
end NonnegativePolynomialChart

