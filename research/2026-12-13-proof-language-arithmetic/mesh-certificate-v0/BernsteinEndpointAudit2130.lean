import BernsteinDirectScale2120
set_option autoImplicit false
namespace CoefficientPole.BernsteinEndpointAudit2130
open BernsteinEnvelope2105 (descend)
open BernsteinLeafMinimum (leafMin rowMin rowMin_iff)
open BernsteinSplitGeneric2040 (left right)

theorem rowFloor (d : Nat) (c : Nat → Int) (D : Int) (N : 0≤D)
    (S : ∀ i, i<d → c i - c (i+1) ≤ D) :
    c 0 - (d:Int)*D ≤ rowMin c d := by
  apply (rowMin_iff c d).mpr
  intro i I
  have T : c 0 - (i:Int)*D ≤ c i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have H := S i I
      have Q := ih (by omega)
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  have J := Int.mul_le_mul_of_nonneg_right (show (i:Int)≤(d:Int) by omega) N
  omega

theorem belowLeaves (d n : Nat) (c : Nat → Int) (m : Int)
    (H : ∀ p : List Bool, p.length=n → m≤rowMin (descend d c p) d) :
    m≤leafMin d n c := by
  induction n generalizing c with
  | zero => exact H [] rfl
  | succ n ih =>
    rw [leafMin,Int.le_min]
    exact ⟨ih _ (fun p P => H (true::p) (by simp [P])),
      ih _ (fun p P => H (false::p) (by simp [P]))⟩

theorem endpointFloor (d n : Nat) (c : Nat → Int) (D E : Int) (N : 0≤D)
    (H : ∀ p : List Bool, p.length=n → E≤descend d c p 0)
    (S : ∀ p : List Bool, p.length=n → ∀ i, i<d →
      descend d c p i - descend d c p (i+1) ≤ D) :
    E - (d:Int)*D ≤ leafMin d n c := by
  apply belowLeaves
  intro p P
  exact Int.le_trans (Int.sub_le_sub_right (H p P) _) (rowFloor _ _ _ N (S p P))

theorem strict (d n : Nat) (c : Nat → Int) (D : Int) (N : 0≤D)
    (H : ∀ p : List Bool, p.length=n → (d:Int)*D<descend d c p 0)
    (S : ∀ p : List Bool, p.length=n → ∀ i, i<d →
      descend d c p i - descend d c p (i+1) ≤ D) :
    0<leafMin d n c := by
  have T := endpointFloor d n c D ((d:Int)*D+1) N (fun p P => Int.add_one_le_of_lt (H p P)) S
  omega

theorem sharp (d : Nat) (D : Int) (N : 0≤D) :
    let c := fun i : Nat => (d:Int)*D - (i:Int)*D
    c 0 = (d:Int)*D ∧ (∀ i, i<d → c i-c (i+1) = D) ∧ rowMin c d=0 := by
  intro c
  have A : c 0 = (d:Int)*D := by simp [c]
  have B : ∀ i, i<d → c i-c (i+1)=D := by
    intro i _
    unfold c
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega
  have V := rowFloor d c D N (fun i I => by rw [B i I]; exact Int.le_refl _)
  have U := (rowMin_iff c d).mp (Int.le_refl _) d (Nat.le_refl _)
  have Z : c d=0 := by simp [c]
  exact ⟨A,B,by omega⟩

#print axioms strict
#print axioms sharp
#print axioms endpointFloor
end CoefficientPole.BernsteinEndpointAudit2130
