import TightStock
import UnevenTriangle
set_option autoImplicit false
namespace EdgeOverlay.Tight
open GaussianCleared TriangleResidual

-- The bound on uneven triangles can be achieved using the least positive
-- stock for exact cellwise repayment, not just a product stock.
theorem triangle_min {a h k : G} (n : Nat) (hn : 0<n) (sep : protectedGrid n a h k)
    (x : Mesh a h) (y : Mesh a k) (w : Mesh (add a h) (sub k h))
    (fx : x.H*n≤x.d) (fy : y.H*n≤y.d) (fw : w.H*n≤w.d) :
    let R : Int := (triple x y w : Nat)
    0<R ∧ ∃ u v j, Cells x R u ∧ Cells y R v ∧ Cells w R j ∧ ∀ im : Bool,
      let E := R*(2*budget h k+2*n*(C h+C (sub k h)+C k))
      let F := (n:Int)*n*(read u x.n im+read j w.n im-read v y.n im);
      -E≤F ∧ F≤E := by
  let R : Int := (triple x y w : Nat)
  obtain ⟨hR,h⟩ := exact_triple x y w
  have hr : 0<R := Int.ofNat_pos.mpr hR
  have hdiv : triple x y w ∣ R.natAbs := by
    change triple x y w ∣ triple x y w
    exact Nat.dvd_refl _
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨j,hj⟩⟩ := (h R).mp hdiv
  exact ⟨hr,u,v,j,hu,hv,hj,fun im => triangle n hn sep hr hu hv hj fx fy fw im⟩

#print axioms triangle_min
end EdgeOverlay.Tight
