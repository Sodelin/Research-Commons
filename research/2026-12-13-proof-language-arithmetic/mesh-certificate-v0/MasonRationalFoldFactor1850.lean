import MasonRationalCommonFactor1845
set_option autoImplicit false
namespace CoefficientPole.MasonRationalFoldFactor
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv fromStocked toStocked)
open MasonTotalRationalLcm (zeroRow trans dividesZero)
open MasonRationalLatticeAbsorption (G L self Same meetCongr joinCongr norm normSame normalized_unique join_normal)
open MasonRationalCommonFactor (times factor mulD scaled)
open MasonRationalLcmFold (unit fromUnit)
open IntegerRowArithmetic (product_eval scale_eval eval_identifies)
open IntegerSynthetic (eval)
abbrev g (xs : List Row) := (MasonRationalGcdFold.compute xs).row
abbrev l (xs : List Row) := (MasonRationalLcmFold.compute xs).row

def unitMul (h : Row) : QDiv (times h unit) h :=
  fromStocked ⟨1,by decide,[1],by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval]
    change eval x h.num=eval x (IntegerRowArithmetic.product h.num [1])*(1+x*0)
    rw [product_eval]
    change eval x h.num=eval x h.num*(1+x*0)*(1+x*0)
    rw [Int.mul_zero,Int.add_zero,Int.mul_one,Int.mul_one]⟩

theorem gcdScale (h : Row) (xs : List Row) :
    Nonempty (Same (g (xs.map (times h))) (times h (g xs))) := by
  induction xs with
  | nil =>
    refine ⟨⟨?_,dividesZero _⟩⟩
    apply fromStocked
    refine ⟨1,by decide,[],?_⟩
    apply eval_identifies
    intro x
    change eval x (IntegerRowArithmetic.scale 1 (IntegerRowArithmetic.product h.num [])) = eval x (IntegerRowArithmetic.product [] [])
    rw [scale_eval,product_eval,product_eval]
    change 1*(eval x h.num*0)=0*0
    rw [Int.mul_zero,Int.mul_zero,Int.mul_zero]
  | cons x xs ih =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := (scaled h x (g xs)).1
    exact ⟨(meetCongr (p:=times h x) (r:=times h x) ⟨self _,self _⟩ A).chain B⟩

def singleton (p : Row) : Same (l [p]) p :=
  ⟨(L p unit).least (self _) (fromUnit _),(L p unit).left⟩

theorem lcmScale (h x : Row) (xs : List Row) :
    Nonempty (Same (l ((x::xs).map (times h))) (times h (l (x::xs)))) := by
  induction xs generalizing x with
  | nil =>
    exact ⟨(singleton (times h x)).chain
      ⟨mulD h (singleton x).backward,mulD h (singleton x).forward⟩⟩
  | cons y ys ih =>
    obtain ⟨A⟩ := ih y
    obtain ⟨B⟩ := (scaled h x (l (y::ys))).2
    exact ⟨(joinCongr (p:=times h x) (r:=times h x) ⟨self _,self _⟩ A).chain B⟩

theorem lcmExact (h : Row) (xs : List Row) :
    Nonempty (Same (l (xs.map (times h))) (times h (l xs))) ↔
    xs ≠ [] ∨ Nonempty (QDiv h unit) := by
  cases xs with
  | nil =>
    exact ⟨fun ⟨D⟩ => .inr ⟨trans (factor h unit) D.backward⟩,
      fun E => by
        obtain ⟨T⟩ := E.resolve_left (fun n=>n rfl)
        exact ⟨⟨fromUnit _,trans (unitMul h) T⟩⟩⟩
  | cons x xs => exact ⟨fun _=>.inl (by intro H; cases H), fun _=>lcmScale h x xs⟩

theorem emptyFails : ¬ Nonempty (Same (l []) (times zeroRow (l []))) := by
  intro H
  obtain ⟨D⟩ := ((lcmExact zeroRow []).mp H).resolve_left (fun n=>n rfl)
  have E := MasonStockLcm.zeroImage (fun _=>rfl) (toStocked D) 0
  exact (by decide : (1:Int) ≠ 0) E

#print axioms gcdScale
#print axioms lcmScale
#print axioms lcmExact
#print axioms emptyFails
end CoefficientPole.MasonRationalFoldFactor
