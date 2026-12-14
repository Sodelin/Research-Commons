import Polygon
open GaussianCleared TriangleResidual Polygon
namespace Scale62
theorem z_scale (d : Int) (n i : Nat) (a b : G) :
    z n i (sc d a) (sc d b) = sc d (z n i a b) := by
  apply Prod.ext <;> simp only [z,sc,add,Int.mul_add,Int.mul_left_comm]
theorem h_scale (d : Int) (a b : G) :
    twice (sub (sc d b) (sc d a)) = sc d (twice (sub b a)) := by
  apply Prod.ext <;> simp only [twice,sc,sub,add,Int.mul_add,Int.mul_sub]
theorem mul_sc (u v : G) (d : Int) : mul u (sc d v) = sc d (mul u v) := by
  apply Prod.ext <;> simp only [sc,mul,Int.mul_sub,Int.mul_add,Int.mul_left_comm]
theorem guard_scale {n d : Int} {v : G} (hd : 0<d) (h : Clear n v) : Clear n (sc d v) := by
  have a : 1≤d*d := by have := Int.mul_pos hd hd;omega
  have b := Int.mul_le_mul_of_nonneg_right a (nonneg v)
  rw [Int.one_mul] at b
  apply Int.le_trans h
  simpa only [normSq,sc,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using b
theorem general (n : Nat) (a b : G) (clear : ∀ i, i<n → Clear n (z n i a b)) :
    ∃ R : Int, 0<R ∧ ∃ f : Nat → G, ∀ d : Int, 0<d → ∀ i, i<n →
      Clear n (z n i (sc d a) (sc d b)) ∧
      TriangleResidual.pay R (z n i (sc d a) (sc d b)) (twice (sub (sc d b) (sc d a))) (f i) := by
  let t : Table := fun i _ => z n i a b
  refine ⟨stock n t,stock_pos _ _,fun i => book t (stock n t) (twice (sub b a)) i 0,?_⟩
  intro d hd i hi
  rw [z_scale,h_scale]
  refine ⟨guard_scale hd (clear i hi),?_⟩
  have e := book_spec (z:=t) (i:=i) (j:=0) (twice (sub b a)) hi (by omega) (clear i hi) (Int.dvd_refl (stock n t))
  unfold TriangleResidual.pay at *
  rw [mul_sc,mul_sc]
  exact congrArg (sc d) e
open Slit (E N)
theorem reference_clear (n i : Nat) (hi : i<n) : Clear n (z n i E N) := by
  have m := margin n E (sub N E) (sub N E) (1,1) 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [zh n i E N N]
  exact m (2*i+1) (2*(0:Nat)) (by omega) (by omega) (by omega)
theorem diamond (n : Nat) : ∃ R : Int, 0<R ∧ ∃ f : Nat → G, ∀ d : Int, 0<d → ∀ i, i<n → Clear n (z n i (sc d E) (sc d N)) ∧ TriangleResidual.pay R (z n i (sc d E) (sc d N)) (twice (sub (sc d N) (sc d E))) (f i) := general n E N (reference_clear n)
example : cell 2 1 0 (sc 2 E) (sc 2 N) = (0,0) := by decide
example : TriangleResidual.pay 2 (z 1 0 (sc 2 E) (sc 2 N)) (twice (sub (sc 2 N) (sc 2 E))) (0,4) := by unfold TriangleResidual.pay; decide
theorem not_literal (n : Nat) (hn : 0<n) (R : Int) (hr : 0<R) :
    ¬∀ d : Int, 0<d → Realized d R n E N := by
  intro all
  let d := R+1
  have hd : 0<d := by unfold d; omega
  let p := z n 0 (sc d E) (sc d N)
  have py : p.2=d := by simp [p,z,sc,add,E,N]
  have big : R<normSq p := by
    have t := Int.mul_le_mul_of_nonneg_right (show 1≤d by omega) (Int.le_of_lt hd)
    rw [Int.one_mul] at t
    have u : 0≤p.1*p.1 := by simpa [normSq] using nonneg (p.1,0)
    unfold normSq
    rw [py]
    unfold d at *;omega
  have dv : R/normSq p=0 := Int.ediv_eq_zero_of_lt (Int.le_of_lt hr) big
  have h := ((all d hd) 0 hn).2
  change TriangleResidual.pay R p _ _ at h
  unfold TriangleResidual.pay cell at h
  change mul (mul (mul (R/normSq p,0) _) (conj p)) p = _ at h
  rw [dv] at h
  have x := congrArg Prod.snd h
  have pos := Int.mul_pos hr (Int.add_pos hd hd)
  simp [mul, twice, sub, add, sc, E, N] at x
  omega
#print axioms not_literal
#print axioms general
#print axioms diamond
end Scale62
