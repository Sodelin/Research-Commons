import Diamond
import SignedReadoutNames
set_option autoImplicit false
namespace Diamond
open Slit GaussianCleared TriangleResidual

def halfTurn (D R : Int) (n : Nat) (im : Bool) :=
  Polygon.q D R n im E N + Polygon.q D R n im N W

theorem half_double (D R : Int) (n : Nat) (im : Bool) :
    Slit.period (Polygon.q D R n im)=2*halfTurn D R n im := by
  have h : Polygon.q D R n im N W=Polygon.q D R n im E N := rotate D R n im E N
  rw [period_four]
  unfold halfTurn
  omega

theorem half_band {D R : Int} {n : Nat} (hd : 0<D) (hr : 0<R) (hn : 0<n)
    (h : Polygon.Realized D R n E N) :
    ∃ Q : Int, 0<Q ∧ ∃ s : Nat → Int,
      (∀ i, i≤count n → QuarterArcBridge.SpeedReceipt n Q (node n i) (s i)) ∧
      let f := fun i => node n (i+1)-node n i
      let L := QuarterArcBridge.lower f s (count n)
      let U := QuarterArcBridge.upper f s (count n)
      (2*(R*L)≤((n:Int)*Q)*halfTurn D R n true ∧
       ((n:Int)*Q)*halfTurn D R n true≤2*(R*U)) ∧
      (4*(R*L)≤((n:Int)*Q)*Slit.period (Polygon.q D R n true) ∧
       ((n:Int)*Q)*Slit.period (Polygon.q D R n true)≤4*(R*U)) := by
  obtain ⟨Q,hQ,s,hs,lo,hi,_⟩ := read_band hd hr hn h
  have a : Polygon.q D R n true N W=Polygon.q D R n true E N := rotate D R n true E N
  refine ⟨Q,hQ,s,hs,?_⟩
  dsimp only at lo hi ⊢
  rw [halfTurn,a,period_four]
  constructor
  · have lo' := Int.mul_le_mul_of_nonneg_left lo (show (0:Int)≤2 by decide)
    have hi' := Int.mul_le_mul_of_nonneg_left hi (show (0:Int)≤2 by decide)
    constructor <;> simp only [show (2:Int)=1+1 by rfl,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul] at * <;> omega
  · have lo' := Int.mul_le_mul_of_nonneg_left lo (show (0:Int)≤4 by decide)
    have hi' := Int.mul_le_mul_of_nonneg_left hi (show (0:Int)≤4 by decide)
    constructor <;> simp only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] at * <;> omega

-- For any exact jointly admitted samples, the strict tests for the actual
-- full turn are the half-turn tests with just the denominator doubled.
def HalfFamily (D : Int) : QuadraticNames.Family :=
  fun n y R => 0<n ∧ 0<R ∧ Polygon.Realized D R n E N ∧ y=halfTurn D R n true
def FullFamily (D : Int) : QuadraticNames.Family :=
  fun n y R => 0<n ∧ 0<R ∧ Polygon.Realized D R n E N ∧ y=Slit.period (Polygon.q D R n true)

theorem exact_family (D : Int) :
    FullFamily D = QuadraticNames.times (HalfFamily D) 2 := by
  funext n y R
  apply propext
  constructor
  · rintro ⟨hn,hr,h,rfl⟩
    exact ⟨_,⟨hn,hr,h,rfl⟩,half_double D R n true⟩
  · rintro ⟨x,⟨hn,hr,h,rfl⟩,rfl⟩
    exact ⟨hn,hr,h,(half_double D R n true).symm⟩

theorem turn_names (D a b : Int) :
    (QuadraticNames.lower (FullFamily D) a b ↔ QuadraticNames.lower (HalfFamily D) a (2*b)) ∧
    (QuadraticNames.upper (FullFamily D) a b ↔ QuadraticNames.upper (HalfFamily D) a (2*b)) := by
  rw [exact_family,Int.mul_comm 2 b]
  exact ⟨QuadraticNames.scale_lower _ _ _ _,QuadraticNames.scale_upper _ _ _ _⟩

theorem turn_supply : ∃ D : Int, 0<D ∧ ∀ n : Nat, 0<n →
    ∃ R : Int, 0<R ∧
      FullFamily D n (Slit.period (Polygon.q D R n true)) R ∧
      HalfFamily D n (halfTurn D R n true) R := by
  let x : Nat → Pt := fun _ => E
  obtain ⟨D,B,hD,_,h⟩ := Polygon.polygon (x:=x) (m:=0) rfl (fun i hi => False.elim (Nat.not_lt_zero i hi))
  refine ⟨D,hD,?_⟩
  intro n hn
  obtain ⟨R,hR,_,hg,_⟩ := h n hn
  have hm : (E,N,N) ∈ Polygon.borders x 0 :=
    .tail _ (.tail _ (.tail _ (.head _)))
  have he := hg (E,N,N) hm
  exact ⟨R,hR,⟨hn,hR,he,rfl⟩,⟨hn,hR,he,rfl⟩⟩

#print axioms turn_supply
#print axioms half_double
#print axioms half_band
#print axioms turn_names
end Diamond
