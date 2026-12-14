import TriangleSupply
set_option autoImplicit false
namespace TriangleResidual
open GaussianCleared

-- A normalized linear margin at three vertices suffices. The geometry and
-- the pole-relative coordinates can first be enlarged by a common factor.
theorem margin (n : Nat) (a h k q : G) (D : Int)
    (hd : 0<D) (size : normSq q ≤ (D+D)*(D+D))
    (ha : D≤dot q a) (hh : D≤dot q (add a h)) (hk : D≤dot q (add a k)) :
    protectedGrid n a h k := by
  intro s t hs ht hst
  let z := port n a h k s t
  have lin : dot q z=(2*n-s-t)*dot q a+s*dot q (add a h)+t*dot q (add a k) := by
    simp only [z,port,dot,sc,add,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have f := Int.mul_le_mul_of_nonneg_left ha (show 0≤2*n-s-t by omega)
  have g := Int.mul_le_mul_of_nonneg_left hh hs
  have r := Int.mul_le_mul_of_nonneg_left hk ht
  have e : (D+D)*n≤dot q z := by
    rw [lin,Int.add_mul,Int.mul_comm D]
    rw [Int.sub_mul,Int.sub_mul,Int.mul_assoc] at f
    omega
  have p := Int.mul_nonneg (show 0≤D+D by omega) (Int.ofNat_nonneg n)
  have j := Int.le_trans (Int.mul_le_mul_of_nonneg_left e p)
    (Int.mul_le_mul_of_nonneg_right e (Int.le_trans p e))
  have lag : dot q z*dot q z+det q z*det q z=normSq q*normSq z := by
    simp only [dot,det,normSq,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have w := Int.mul_le_mul_of_nonneg_right size (nonneg z)
  have sq := square (det q z)
  have a' : (D+D)*n*((D+D)*n)≤(D+D)*(D+D)*normSq z := by omega
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (show 0<D+D by omega) (show 0<D+D by omega))
  simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using a'

theorem rescale (n : Nat) (a h k q : G)
    (ha : 0<dot q a) (hh : 0<dot q (add a h)) (hk : 0<dot q (add a k)) :
    let D := normSq q+1
    protectedGrid n (sc D a) (sc D h) (sc D k) := by
  let D := normSq q+1
  have hd : 0<D := by have := nonneg q;unfold D;omega
  have bound : normSq q≤(D+D)*(D+D) := by
    have y := Int.mul_le_mul_of_nonneg_left (show 1≤D+D by omega) (show 0≤D+D by omega)
    rw [Int.mul_one] at y
    unfold D at *;omega
  have lift (z : G) (p : 0<dot q z) : D≤dot q (sc D z) := by
    have l := Int.mul_le_mul_of_nonneg_left (show 1≤dot q z by omega) (Int.le_of_lt hd)
    rw [Int.mul_one] at l
    simpa only [dot,sc,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using l
  have split (z : G) : add (sc D a) (sc D z)=sc D (add a z) := by
    simp only [sc,add,Int.mul_add]
  exact margin _ _ _ _ q D hd bound (lift _ ha)
    (by rw [split];exact lift _ hh) (by rw [split];exact lift _ hk)

def budget (h k : G) := normSq (quartic h k)+normSq (cubic h k)+1

theorem guarded (n : Nat) (a h k q : G) (hn : 0<n)
    (ha : 0<dot q a) (hh : 0<dot q (add a h)) (hk : 0<dot q (add a k)) :
    let D := normSq q+1
    let A := sc D a
    let U := sc D h
    let W := sc D k
    let R := ledger n A U W
    let H := book (hz n A U W) R (twice U)
    let V := book (vz n A U W) R (twice W)
    let J := book (jz n A U W) R (twice (sub W U))
    let B := budget U W
    0<R ∧ ∀ im : Bool,
      -(2*(R*B))≤((n:Int)*n)*boundary n H V J im ∧
      ((n:Int)*n)*boundary n H V J im≤2*(R*B) := by
  let D := normSq q+1
  let U := sc D h
  let W := sc D k
  have l := nonneg (quartic U W)
  have r := nonneg (cubic U W)
  have b : 1≤budget U W := by unfold budget;omega
  have e := Int.mul_le_mul_of_nonneg_right b (show 0≤budget U W by omega)
  rw [Int.one_mul] at e
  exact actual n _ U W (budget U W) hn (by omega)
    (Int.le_trans (by unfold budget;omega) e) (Int.le_trans (by unfold budget;omega) e)
    (rescale n a h k q ha hh hk)

#print axioms margin
#print axioms rescale
#print axioms guarded
end TriangleResidual
