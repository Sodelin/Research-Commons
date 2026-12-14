import ArcReceiptSupply
set_option autoImplicit false
namespace QuarterArcBridge

-- A bracket exists at every positive rational precision A/B, without
-- supplying a grid, a completed value, or a global stock.
theorem rational_precision (A B : Int) (hA : 0<A) (hB : 0<B) :
    ∃ n : Nat, ∃ Q : Int, 0<Q ∧ 0<(n:Int) ∧ ∃ speed : Nat → Int,
      (∀ i, i≤n → SpeedReceipt (n:Int) Q (i:Int) (speed i)) ∧
      0≤upper (fun _ => 1) speed n-lower (fun _ => 1) speed n ∧
      B*(upper (fun _ => 1) speed n-lower (fun _ => 1) speed n) < A*((n:Int)*Q) := by
  let n : Nat := (B+1).toNat
  have nval : (n:Int)=B+1 := Int.toNat_of_nonneg (by omega)
  have hn : 0<(n:Int) := by omega
  obtain ⟨Q,hQ,v,hR⟩ := speed_receipts_exist (fun i => (i:Int)) n (n:Int) hn
  have hw := actual_bracket (fun i => (i:Int)) v n (n:Int) Q 1 hn rfl rfl
    (fun i _ => by change (0:Int)≤(i:Int); omega)
    (fun i _ => by change (i:Int)≤((i+1:Nat):Int); omega)
    (fun i _ => by change ((i+1:Nat):Int)-(i:Int)≤1; omega) hR
  have step (i : Nat) : ((i+1:Nat):Int)-(i:Int)=1 := by omega
  simp only [step,Int.one_mul] at hw
  have hb := Int.mul_le_mul_of_nonneg_left hw (Int.le_of_lt hB)
  have hd := Int.mul_lt_mul_of_pos_right (show B<(n:Int) by omega) hQ
  have ha := Int.mul_le_mul_of_nonneg_right (show 1≤A by omega)
    (Int.le_of_lt (Int.mul_pos hn hQ))
  rw [Int.one_mul] at ha
  have nonneg : lower (fun _ => 1) v n≤upper (fun _ => 1) v n := by
    apply total_le
    intro i hi
    simp only [Int.one_mul]
    exact speed_antitone (n:Int) Q (i:Int) ((i+1:Nat):Int) _ _ hn
      (by omega) (by omega) (hR i (by omega)) (hR (i+1) (by omega))
  exact ⟨n,Q,hQ,hn,v,hR,by omega,Int.lt_of_lt_of_le (Int.lt_of_le_of_lt hb hd) ha⟩

#print axioms rational_precision
end QuarterArcBridge
