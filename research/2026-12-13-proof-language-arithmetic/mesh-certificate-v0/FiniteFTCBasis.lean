import FiniteFTC
set_option autoImplicit false
namespace FiniteFTC.Basis
private theorem zero_roll (n : Nat) : roll (fun _ => 0) n = 0 :=
  Nat.rec (motive := fun n => roll (fun _ => 0) n = 0) rfl (fun _ ih => Eq.trans (Int.add_zero _) ih) n

private theorem sub_zero (a : Int) : a - 0 = a :=
  Eq.trans (Int.sub_eq_add_neg (a := a) (b := 0)) (Int.add_zero a)

theorem endpoint_from_residual (L U : Int) (F x : Nat → Int) (n : Nat)
    (bounds : ∀ i, i<n → L*(x (i+1)-x i) ≤ F (i+1)-F i ∧
                         F (i+1)-F i ≤ U*(x (i+1)-x i)) :
    L*(x n-x 0)≤F n-F 0 ∧ F n-F 0≤U*(x n-x 0)  :=
  let h := residual L U F x (fun _ => 0) n
    (fun i hi =>
      Eq.mpr
        (congrArg (fun a => L*(x (i+1)-x i) ≤ a ∧ a ≤ U*(x (i+1)-x i))
          (sub_zero (F (i+1)-F i)))
        (bounds i hi))
  Eq.mp
    (congrArg (fun a => L*(x n-x 0)≤a ∧ a≤U*(x n-x 0))
      (Eq.trans (congrArg (fun k => F n-F 0-k) (zero_roll n))
        (sub_zero (F n-F 0))))
    h

#print axioms endpoint_from_residual
end FiniteFTC.Basis
