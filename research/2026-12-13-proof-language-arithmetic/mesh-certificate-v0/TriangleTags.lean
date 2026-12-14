import TriangleMargin
set_option autoImplicit false
namespace TriangleResidual
open GaussianCleared DirectContourSums

-- Relative to midpoint z and step h, the tag fraction is (l+t)/(2*l).
-- The positive scale l can differ for every edge, including endpoints.
def tagged (N S : Int) (z h v : G) :=
  ∃ l t : Int, 0<l ∧ -l≤t ∧ t≤l ∧
    Clear (N*l) (add (sc l z) (sc t h)) ∧
    pay S (add (sc l z) (sc t h)) (sc l (twice h)) v

theorem up {R : Int} {x p u : G} (S : Int) (h : pay R x p u) :
    pay (S*R) x p (sc S u) := by
  have e (a : G) : sc S a=mul (S,0) a := by simp [sc,mul]
  unfold pay at *
  rw [e,assoc,h,←assoc,show mul (S,0) (R,0)=(S*R,0) by simp [mul]]

def cost (h : G) := normSq h+normSq h

theorem tag_change {R S N : Int} {z h u v : G} (hr : 0<R) (hs : 0<S)
    (mid : Clear N z) (a : pay R z (twice h) u) (b : tagged N S z h v) (im : Bool) :
    -(S*R*cost h)≤(N*N)*(S*part im u-R*part im v) ∧
    (N*N)*(S*part im u-R*part im v)≤S*R*cost h := by
  obtain ⟨l,t,hl,lt,tl,clear,p⟩ := b
  have p' := up R p
  rw [Int.mul_comm R S] at p'
  have e := cross (up S a) p'
  have num : sub (mul (twice h) (add (sc l z) (sc t h))) (mul (sc l (twice h)) z)
      = sc (t+t) (mul h h) := by
    apply Prod.ext <;> simp only [sc,twice,sub,add,mul,Int.mul_add,Int.add_mul,Int.mul_sub,
      Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] <;> omega
  rw [num] at e
  have norm (c : Int) (x : G) : normSq (sc c x)=c*c*normSq x := by
    simp only [sc,normSq,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have cap : normSq (sc (t+t) (mul h h))≤(l*cost h)*(l*cost h) := by
    rw [norm,norm_mul]
    have f := Int.mul_nonneg (show 0≤l-t by omega) (show 0≤l+t by omega)
    rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm t l] at f
    have g := Int.mul_le_mul_of_nonneg_right (show t*t≤l*l by omega) (square (normSq h))
    simp only [cost,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at g ⊢
    omega
  have c : 0≤cost h := Int.add_nonneg (nonneg _) (nonneg _)
  have j := component im (Int.mul_pos hs hr) (Int.mul_nonneg (Int.le_of_lt hl) c) e
    (combine mid clear) cap
  have pp : part im (sub (sc S u) (sc R v))=S*part im u-R*part im v := by
    cases im <;> rfl
  rw [pp] at j
  constructor <;> apply Int.le_of_mul_le_mul_left _ hl <;>
    simp only [Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at j ⊢ <;> omega

theorem family (n : Nat) (R S : Int) (z u v : Nat → G) (h : G)
    (hr : 0<R) (hs : 0<S)
    (apps : ∀ i, i<n → Clear n (z i) ∧ pay R (z i) (twice h) (u i) ∧ tagged n S (z i) h (v i))
    (im : Bool) :
    let E := ((n:Int)*n)*(S*total (fun i => part im (u i)) n - R*total (fun i => part im (v i)) n);
    -((n:Int)*(S*R*cost h))≤E ∧ E≤(n:Int)*(S*R*cost h) := by
  let f := fun i => ((n:Int)*n)*(S*part im (u i)-R*part im (v i))
  have g (i : Nat) (hi : i<n) := tag_change hr hs (apps i hi).1 (apps i hi).2.1 (apps i hi).2.2 im
  have j := And.intro (total_lower f n (S*R*cost h) (fun i hi => (g i hi).1))
    (total_upper f n (S*R*cost h) (fun i hi => (g i hi).2))
  unfold f at j
  rw [scale_total,total_sub,scale_total,scale_total] at j
  exact j

def tariff (h k : G) := cost h+cost (sub k h)+cost k

theorem replace (n : Nat) (S : Int) (a h k : G) (H V J : Table) (hn : 0<n) (hs : 0<S)
    (sep : protectedGrid n a h k)
    (th : ∀ i, i<n → tagged n S (hz n a h k i 0) h (H i 0))
    (tv : ∀ i, i<n → tagged n S (vz n a h k 0 i) k (V 0 i))
    (tj : ∀ i, i<n → tagged n S (jz n a h k (n-i-1) i) (sub k h) (J (n-i-1) i))
    (im : Bool) :
    let E := S*(2*budget h k+(n:Int)*tariff h k);
    -E≤((n:Int)*n)*boundary n H V J im ∧ ((n:Int)*n)*boundary n H V J im≤E := by
  let R := ledger n a h k
  have l := nonneg (quartic h k)
  have r := nonneg (cubic h k)
  have b : 1≤budget h k := by unfold budget;omega
  have e := Int.mul_le_mul_of_nonneg_right b (show 0≤budget h k by omega)
  rw [Int.one_mul] at e
  obtain ⟨hr,p⟩ := actual n a h k (budget h k) hn (by omega)
    (Int.le_trans (by unfold budget;omega) e) (Int.le_trans (by unfold budget;omega) e) sep
  have ph : stock n (hz n a h k) ∣ R := Int.dvd_mul_right _ _
  have pv : stock n (vz n a h k) ∣ R := Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_left _ _)
  have pj : stock n (jz n a h k) ∣ R := Int.dvd_trans (Int.dvd_mul_left _ _) (Int.dvd_mul_left _ _)
  have sh (i : Nat) (hi : i<n) : Clear n (hz n a h k i 0) :=
    sep (2*i+1) (2*((0:Nat):Int)) (by omega) (by omega) (by omega)
  have sv (i : Nat) (hi : i<n) : Clear n (vz n a h k 0 i) :=
    sep (2*((0:Nat):Int)) (2*i+1) (by omega) (by omega) (by omega)
  have sj (i : Nat) (hi : i<n) : Clear n (jz n a h k (n-i-1) i) :=
    sep (2*((n-i-1:Nat):Int)+1) (2*i+1) (by omega) (by omega) (by omega)
  have x := family n R S (fun i => hz n a h k i 0)
    (fun i => book (hz n a h k) R (twice h) i 0) (fun i => H i 0) h hr hs
    (fun i hi => ⟨sh i hi,book_spec _ hi hn (sh i hi) ph,th i hi⟩) im
  have y := family n R S (fun i => vz n a h k 0 i)
    (fun i => book (vz n a h k) R (twice k) 0 i) (fun i => V 0 i) k hr hs
    (fun i hi => ⟨sv i hi,book_spec _ hn hi (sv i hi) pv,tv i hi⟩) im
  have z := family n R S (fun i => jz n a h k (n-i-1) i)
    (fun i => book (jz n a h k) R (twice (sub k h)) (n-i-1) i)
    (fun i => J (n-i-1) i) (sub k h) hr hs
    (fun i hi => ⟨sj i hi,book_spec _ (by omega) hi (sj i hi) pj,tj i hi⟩) im
  have m := Int.mul_le_mul_of_nonneg_left (p im).1 (Int.le_of_lt hs)
  have u := Int.mul_le_mul_of_nonneg_left (p im).2 (Int.le_of_lt hs)
  dsimp only
  constructor <;> apply Int.le_of_mul_le_mul_left _ hr <;>
    simp only [R,tariff,boundary,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
      Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at x y z m u ⊢ <;>
      omega

#print axioms tag_change
#print axioms family
#print axioms replace
end TriangleResidual
