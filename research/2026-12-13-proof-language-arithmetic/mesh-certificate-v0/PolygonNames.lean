import Polygon
import QuadraticNames
set_option autoImplicit false
namespace Polygon
open Slit TriangleResidual

def pairedReadout (x : Nat → Pt) (m : Nat) (D : Int) (im : Bool) : QuadraticNames.Joint :=
  fun n u v R =>
    let Q := q D R n im
    0<n ∧ 0<R ∧
    (∀ f ∈ Slit.ledger x m, factorF D n f ∣ R) ∧
    (∀ f ∈ borders x m, Realized D R n f.1 f.2.1) ∧
    u = Slit.path Q x m ∧
    v = Slit.path Slit.hit x m * Slit.period Q

theorem paired_rate {x : Nat → Pt} {m : Nat} {D B : Int}
    (closed : x m=x 0) (guard : ∀ i, i<m → Slit.Edge (x i) (x (i+1)))
    (hD : 0<D) (hB : 0<B)
    (ss : Size (Slit.ledger x m ++ borders x m) D)
    (bb : ∀ f ∈ Slit.ledger x m, cost D f≤B) (im : Bool) :
    QuadraticNames.good (pairedReadout x m D im) (6*(m:Int)*B) := by
  intro n u v R P
  obtain ⟨hn,hr,divs,_,rfl,rfl⟩ := P
  have a : Slit.Alt (scaled D R n im) := by
    intro u v
    unfold scaled q
    rw [alt R n im (sc D u) (sc D v),Int.mul_neg]
  have j := Slit.loop_bound closed guard a (Int.le_of_lt (Int.mul_pos (show (0:Int)<2 by decide)
    (Int.mul_pos hr hB))) (by
      intro f hf _
      have t : f ∈ Slit.ledger x m ++ borders x m := List.mem_append.mpr (.inl hf)
      obtain ⟨p,y,w,z,v⟩ := ss f t
      exact bound f hn hr hB (clean_of n D hD _ _ _ p y w z v) (bb f hf) (divs f hf) im)
  have e : Slit.period (scaled D R n im)=((n:Int)*n)*Slit.period (q D R n im) := by
    simp only [Slit.period,scaled,Int.mul_add]
  dsimp only at j
  rw [scaled_path,e,Int.mul_left_comm (Slit.path Slit.hit x m),←Int.mul_sub] at j
  have cap : 3*(m:Int)*(2*(R*B))=6*(m:Int)*B*R := by
    calc
      3*(m:Int)*(2*(R*B)) = (3*2)*(m:Int)*B*R := by
        simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      _ = _ := rfl
  rw [cap] at j
  exact ⟨hr,j⟩

-- No rate is part of an admitted reading. Prove it at every admissible stock,
-- and construct such a stock at every positive resolution.
theorem polygon_names {x : Nat → Pt} {m : Nat} (closed : x m=x 0)
    (guard : ∀ i, i<m → Slit.Edge (x i) (x (i+1))) :
    ∃ D : Int, 0<D ∧
      (∀ n : Nat, 0<n → ∃ R : Int, ∀ im : Bool, ∃ u v,
        pairedReadout x m D im n u v R) ∧
      ∀ (im : Bool) (a b : Int), 0<b →
        let P := pairedReadout x m D im
        (QuadraticNames.lower (QuadraticNames.left P) a b ↔
          QuadraticNames.lower (QuadraticNames.right P) a b) ∧
        (QuadraticNames.upper (QuadraticNames.left P) a b ↔
          QuadraticNames.upper (QuadraticNames.right P) a b) := by
  let all := Slit.ledger x m ++ borders x m
  obtain ⟨D,hD,s⟩ := chooseD all (by
    intro f hf
    exact (List.mem_append.mp hf).elim (Slit.guards guard f) (borders_safe guard f))
  obtain ⟨B,hB,c⟩ := chooseB (Slit.ledger x m) D
  refine ⟨D,hD,?_,?_⟩
  · intro n hn
    obtain ⟨R,hR,r⟩ := chooseR all D n
    refine ⟨R,?_⟩
    intro im
    let Q := q D R n im
    refine ⟨Slit.path Q x m, Slit.path Slit.hit x m * Slit.period Q,
      hn,hR,fun f hf => r f (List.mem_append.mpr (.inl hf)),?_,rfl,rfl⟩
    intro f hf
    have t : f ∈ all := List.mem_append.mpr (.inr hf)
    obtain ⟨p,y,w,z,v⟩ := s f t
    exact first f (clean_of n D hD _ _ _ p y w z v) (r f t)
  · intro im a b hb
    have Cpos : 0≤6*(m:Int)*B :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (Int.le_of_lt hB)
    have H := paired_rate closed guard hD hB s c im
    exact ⟨QuadraticNames.lower_iff Cpos hb H,QuadraticNames.upper_iff Cpos hb H⟩

#print axioms paired_rate
#print axioms polygon_names
end Polygon
