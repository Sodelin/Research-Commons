import BoundaryArea
import InscribedDefect
set_option autoImplicit false
namespace BoundaryArea

theorem same_total (f g : Nat → Int) (n : Nat) (h : ∀ i, i<n → f i=g i) :
    BoundaryArea.total f n=InscribedDefect.total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BoundaryArea.total,InscribedDefect.total,ih (fun i hi => h i (by omega))]
    rw [h n (by omega)]

-- Exact local fan measurements can come from independently supplied
-- length/support receipts. The following glue proves the whole boundary
-- estimate and does not appeal to an already-known circular formula.
theorem chord_limit (x : Nat → Pt) (p : Pt) (n : Nat) (closed : x n=x 0)
    (edge support : Nat → Int) (r H : Int)
    (pay : ∀ i, i<n → fan p (x i) (x (i+1))=edge i*support i)
    (bounds : ∀ i, i<n → 0≤edge i ∧ edge i≤H ∧ support i≤r ∧ 2*r≤2*support i+edge i) :
    let P := BoundaryArea.total edge n;
    let A2 := twiceSigned x n;
    0≤r*P-A2 ∧ 2*(r*P-A2)≤H*P := by
  have e := same_total _ _ n (fun i _ => (rfl : edge i=edge i))
  have a := same_total _ _ n pay
  rw [cancel x p n closed] at a
  dsimp only
  rw [e,a]
  exact InscribedDefect.linear_limit edge support n r H bounds

-- The two errors have the same anchor, so they do not add within
-- a single grid. Here I is doubled signed inscribed area, D is
-- a candidate doubled disk area, and RP is radius times perimeter.
theorem anchored_compare (I D RP gap geom : Int)
    (disk : I≤D ∧ D≤I+gap) (perim : I≤RP ∧ RP≤I+geom) :
    -geom≤D-RP ∧ D-RP≤gap := by
  obtain ⟨a,b⟩ := disk
  obtain ⟨c,d⟩ := perim
  exact ⟨by omega,by omega⟩

theorem two_grid_compare (I J D RP SP g₁ g₂ e₁ e₂ : Int)
    (disk₁ : I≤D ∧ D≤I+g₁) (disk₂ : J≤D ∧ D≤J+g₂)
    (perim₁ : I≤RP ∧ RP≤I+e₁) (perim₂ : J≤SP ∧ SP≤J+e₂) :
    -(g₁+e₂)≤RP-SP ∧ RP-SP≤e₁+g₂ := by
  obtain ⟨l₁,u₁⟩ := anchored_compare I D RP g₁ e₁ disk₁ perim₁
  obtain ⟨l₂,u₂⟩ := anchored_compare J D SP g₂ e₂ disk₂ perim₂
  exact ⟨by omega,by omega⟩

#print axioms two_grid_compare
#print axioms chord_limit
end BoundaryArea
