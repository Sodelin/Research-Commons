import TriangleResidual
set_option autoImplicit false
namespace TriangleResidual
open GaussianCleared

def product (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n+1 => product f n * f n

theorem product_pos (f : Nat → Int) (n : Nat) (hf : ∀ i, 0<f i) : 0<product f n := by
  induction n with
  | zero => exact Int.zero_lt_one
  | succ n ih => exact Int.mul_pos ih (hf n)

theorem factor (f : Nat → Int) (n i : Nat) (hi : i<n) : f i ∣ product f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [product]
    by_cases e : i=n
    · rw [e];exact Int.dvd_mul_left _ _
    · exact Int.dvd_trans (ih (by omega)) (Int.dvd_mul_right _ _)

def stock (n : Nat) (z : Table) :=
  product (fun i => product (fun j => if 0<normSq (z i j) then normSq (z i j) else 1) n) n

theorem stock_pos (n : Nat) (z : Table) : 0<stock n z :=
  product_pos _ _ (fun _ => product_pos _ _ (fun _ => by split <;> omega))

theorem stocked (n : Nat) (z : Table) (i j : Nat) (hi : i<n) (hj : j<n)
    (p : 0<normSq (z i j)) : normSq (z i j) ∣ stock n z := by
  unfold stock
  apply Int.dvd_trans _ (factor _ _ i hi)
  have f := factor (fun j => if 0<normSq (z i j) then normSq (z i j) else 1) n j hj
  dsimp only at f
  rwa [if_pos p] at f

def book (z : Table) (R : Int) (h : G) : Table := fun i j =>
  mul (mul (R / normSq (z i j),0) h) (conj (z i j))

theorem book_spec {n i j : Nat} {z : Table} {R : Int} (h : G)
    (hi : i<n) (hj : j<n) (p : Clear n (z i j)) (hs : stock n z ∣ R) :
    pay R (z i j) h (book z R h i j) := by
  have hn : 0<(n:Int) := by omega
  have d := Int.dvd_trans (stocked n z i j hi hj (Int.lt_of_lt_of_le (Int.mul_pos hn hn) p)) hs
  unfold book pay
  rw [assoc,comm (conj _),inv_exact,comm _ (normSq (z i j),0),←assoc]
  have e : mul (normSq (z i j),0) (R/normSq (z i j),0)=(R,0) := by
    simp only [mul,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.add_zero,Int.mul_ediv_cancel' d]
  rw [e]

def sc (t : Int) (a : G) : G := (t*a.1,t*a.2)
def port (n : Nat) (a h k : G) (s t : Int) :=
  add (add (sc (2*n) a) (sc s h)) (sc t k)
def protectedGrid (n : Nat) (a h k : G) :=
  ∀ s t : Int, 0≤s → 0≤t → s+t≤2*n → Clear n (port n a h k s t)
def hz (n : Nat) (a h k : G) : Table := fun i j => port n a h k (2*i+1) (2*j)
def vz (n : Nat) (a h k : G) : Table := fun i j => port n a h k (2*i) (2*j+1)
def jz (n : Nat) (a h k : G) : Table := fun i j => port n a h k (2*i+1) (2*j+1)

theorem places (n i j : Nat) (a h k : G) :
    let b := jz n a h k i j
    sub b k=hz n a h k i j ∧ add b k=hz n a h k i (j+1) ∧
    sub b h=vz n a h k i j ∧ add b h=vz n a h k (i+1) j := by
  dsimp only
  simp only [hz,vz,jz,port,sc,sub,add,Int.natCast_add,Int.natCast_one,
    Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Prod.ext <;> dsimp only <;> omega

def ledger (n : Nat) (a h k : G) :=
  stock n (hz n a h k)*(stock n (vz n a h k)*stock n (jz n a h k))

theorem actual (n : Nat) (a h k : G) (B : Int) (hn : 0<n) (hb : 0≤B)
    (q : normSq (quartic h k)≤B*B) (c : normSq (cubic h k)≤B*B)
    (sep : protectedGrid n a h k) :
    let R := ledger n a h k
    let H := book (hz n a h k) R (twice h)
    let V := book (vz n a h k) R (twice k)
    let J := book (jz n a h k) R (twice (sub k h))
    0<R ∧ ∀ im : Bool,
      -(2*(R*B))≤((n:Int)*n)*boundary n H V J im ∧
      ((n:Int)*n)*boundary n H V J im≤2*(R*B) := by
  let R := ledger n a h k
  have hr : 0<R := Int.mul_pos (stock_pos _ _) (Int.mul_pos (stock_pos _ _) (stock_pos _ _))
  have ph : stock n (hz n a h k) ∣ R := Int.dvd_mul_right _ _
  have pv : stock n (vz n a h k) ∣ R := Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_left _ _)
  have pj : stock n (jz n a h k) ∣ R := Int.dvd_trans (Int.dvd_mul_left _ _) (Int.dvd_mul_left _ _)
  have sh (i j : Nat) (hij : i+j<n) : Clear n (hz n a h k i j) :=
    sep (2*i+1) (2*j) (by omega) (by omega) (by omega)
  have sv (i j : Nat) (hij : i+j<n) : Clear n (vz n a h k i j) :=
    sep (2*i) (2*j+1) (by omega) (by omega) (by omega)
  have sj (i j : Nat) (hij : i+j<n) : Clear n (jz n a h k i j) :=
    sep (2*i+1) (2*j+1) (by omega) (by omega) (by omega)
  refine ⟨hr,fun im => contour n R B h k _ _ _ (by omega) hr hb q c ?_ ?_ im⟩
  · intro j i hj hi
    refine ⟨jz n a h k i j,?_⟩
    unfold validBlock
    obtain ⟨l,r,u,v⟩ := places n i j a h k
    rw [l,r,u,v]
    exact ⟨sh _ _ (by omega),sh _ _ (by omega),sv _ _ (by omega),sv _ _ (by omega),
      book_spec _ (by omega) (by omega) (sh _ _ (by omega)) ph,
      book_spec _ (by omega) (by omega) (sh _ _ (by omega)) ph,
      book_spec _ (by omega) (by omega) (sv _ _ (by omega)) pv,
      book_spec _ (by omega) (by omega) (sv _ _ (by omega)) pv⟩
  · intro j hj
    let i := n-j-1
    refine ⟨jz n a h k i j,?_⟩
    unfold validTip
    obtain ⟨l,_,u,_⟩ := places n i j a h k
    rw [l,u]
    exact ⟨sh _ _ (by omega),sv _ _ (by omega),sj _ _ (by omega),
      book_spec _ (by omega) (by omega) (sh _ _ (by omega)) ph,
      book_spec _ (by omega) (by omega) (sv _ _ (by omega)) pv,
      book_spec _ (by omega) (by omega) (sj _ _ (by omega)) pj⟩

#print axioms book_spec
#print axioms places
#print axioms actual
end TriangleResidual
