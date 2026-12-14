import DiamondCrossReading
set_option autoImplicit false
namespace Diamond
open QuarterArcBridge IntervalOverlap Slit Polygon

theorem both_endpoints {D R : Int} {n : Nat} (hd : 0<D) (hr : 0<R) (hn : 0<n)
    (h : Realized D R n E N)
    (y s : Nat → Int) (m : Nat) (e W H : Int)
    (he : 0<e) (hw : 0<W) (first : y 0=0) (last : y m=e)
    (ordY : ∀ j, j<m → y j≤y (j+1))
    (mesh : ∀ j, j<m → y (j+1)-y j≤H)
    (rc : ∀ j, j≤m → SpeedReceipt e W (y j) (s j)) :
    let V := Polygon.q D R n true E N
    let err := (2*e+(n:Int)*H)*(R*W)
    (n:Int)*(W*e*V-R*lowArc y s m) ≤ err ∧
    (n:Int)*(R*highArc y s m-W*e*V) ≤ err := by
  have p := Int.mul_pos he hw
  have q := cross_independent y y s s m m e e W W he he hw hw first first last last ordY ordY rc rc
  have l := (cross_reading hd hr hn h y s m e W H (lowArc y s m) (e*W) he hw p
    first last ordY mesh rc (Int.le_refl _) q).1
  have u := (cross_reading hd hr hn h y s m e W H (highArc y s m) (e*W) he hw p
    first last ordY mesh rc q (Int.le_refl _)).2
  dsimp only
  constructor <;> apply Int.le_of_mul_le_mul_left _ he <;>
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l u ⊢
  · exact l
  · exact u

#print axioms both_endpoints
end Diamond
