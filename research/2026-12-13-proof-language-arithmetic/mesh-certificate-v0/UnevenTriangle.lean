import EdgeMidpoint
set_option autoImplicit false
namespace EdgeOverlay
open GaussianCleared TriangleResidual DirectContourSums

def read (u : Nat → G) (m : Nat) (im : Bool) := total (fun i => part im (u i)) m

theorem thin {a h : G} (n : Nat) (hn : 0<n) (g : ∀ i, i<n → Clear n (z a h n i))
    {x : Mesh a h} {R S : Int} {u v : Nat → G} (hr : 0<R) (hs : 0<S)
    (c : Cells x R u) (p : ∀ i, i<n → pay S (z a h n i) (twice h) (v i))
    (fine : x.H*n≤x.d) (im : Bool) :
    let E := R*S*(C h+C h)
    let F := (n:Int)*(S*read u x.n im-R*read v n im);
    -E≤F ∧ F≤E := by
  obtain ⟨l,r⟩ := midpoint n hn g hr hs c p im
  have w := Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_right (Int.add_le_add fine (Int.le_refl x.d))
      (show 0≤C h from Int.mul_nonneg (by decide) (nonneg h))) (Int.le_of_lt (Int.mul_pos hr hs))
  dsimp only [read]
  constructor <;> apply Int.le_of_mul_le_mul_left _ x.hd <;>
    simp only [Int.mul_neg,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l r w ⊢ <;> omega

theorem triangle {a h k : G} (n : Nat) (hn : 0<n) (sep : protectedGrid n a h k)
    {x : Mesh a h} {y : Mesh a k} {w : Mesh (add a h) (sub k h)}
    {R : Int} {u v j : Nat → G} (hr : 0<R)
    (px : Cells x R u) (py : Cells y R v) (pw : Cells w R j)
    (fx : x.H*n≤x.d) (fy : y.H*n≤y.d) (fw : w.H*n≤w.d) (im : Bool) :
    let E := R*(2*budget h k+2*n*(C h+C (sub k h)+C k))
    let F := (n:Int)*n*(read u x.n im+read j w.n im-read v y.n im);
    -E≤F ∧ F≤E := by
  let S := ledger n a h k
  have l := nonneg (quartic h k)
  have r := nonneg (cubic h k)
  have b : 1≤budget h k := by unfold budget;omega
  have e := Int.mul_le_mul_of_nonneg_right b (show 0≤budget h k by omega)
  rw [Int.one_mul] at e
  obtain ⟨hs,p⟩ := actual n a h k (budget h k) hn (by omega)
    (Int.le_trans (by unfold budget;omega) e) (Int.le_trans (by unfold budget;omega) e) sep
  have ph : stock n (hz n a h k) ∣ S := Int.dvd_mul_right _ _
  have pv : stock n (vz n a h k) ∣ S := Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_left _ _)
  have pj : stock n (jz n a h k) ∣ S := Int.dvd_trans (Int.dvd_mul_left _ _) (Int.dvd_mul_left _ _)
  have sh (i : Nat) (hi : i<n) : Clear n (z a h n i) := by
    rw [horizontal a h k]
    exact sep _ _ (by omega) (by omega) (by omega)
  have sv (i : Nat) (hi : i<n) : Clear n (z a k n i) := by
    rw [vertical a h k]
    exact sep _ _ (by omega) (by omega) (by omega)
  have sj (i : Nat) (hi : i<n) : Clear n (z (add a h) (sub k h) n i) := by
    rw [diagonal a h k n i hi]
    exact sep _ _ (by omega) (by omega) (by omega)
  have X := thin n hn sh hr hs px (v:=fun i => book (hz n a h k) S (twice h) i 0)
    (fun i hi => by have g := sh i hi;rw [horizontal a h k] at g ⊢;exact book_spec _ hi hn g ph) fx im
  have Y := thin n hn sv hr hs py (v:=fun i => book (vz n a h k) S (twice k) 0 i)
    (fun i hi => by have g := sv i hi;rw [vertical a h k] at g ⊢;exact book_spec _ hn hi g pv) fy im
  have W := thin n hn sj hr hs pw (v:=fun i => book (jz n a h k) S (twice (sub k h)) (n-i-1) i)
    (fun i hi => by have g := sj i hi;rw [diagonal a h k n i hi] at g ⊢;exact book_spec _ (by omega) hi g pj) fw im
  have lift {a b : Int} (c : -a≤b ∧ b≤a) (d : Int) (hd : 0≤d) :=
    And.intro (Int.mul_le_mul_of_nonneg_left c.1 hd) (Int.mul_le_mul_of_nonneg_left c.2 hd)
  have A := lift X _ (Int.ofNat_nonneg n)
  have B := lift Y _ (Int.ofNat_nonneg n)
  have D := lift W _ (Int.ofNat_nonneg n)
  have P := lift (p im) _ (Int.le_of_lt hr)
  dsimp only
  constructor <;> apply Int.le_of_mul_le_mul_left _ hs <;>
    simp only [S,read,boundary,show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,
      Int.mul_neg,Int.neg_mul,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at A B D P ⊢ <;> omega

#print axioms triangle
end EdgeOverlay
