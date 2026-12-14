import LipschitzGrid
import ArbitraryTag
set_option autoImplicit false
namespace DensityGraph
open ModulusZone LipschitzGrid

def Graph (f : Value → Value) (x y : Value) : Prop :=
  0≤x.v ∧ x.v≤x.d ∧ gap (f x) y=0

theorem rate_lip (f : Value → Value) (M : Int) (hm : 0≤M) (h : Rate f M) :
    ArbitraryTag.Lip (Graph f) M := by
  intro x y u v hu hv H hx hy
  have nxy : 0<width x y := Int.mul_pos x.pos y.pos
  have nfv : 0<width (f x) (f y) := Int.mul_pos (f x).pos (f y).pos
  have nuv : 0<width u v := Int.mul_pos u.pos v.pos
  have a : u.v*(f x).d=(f x).v*u.d := by
    have z := hu.2.2
    unfold gap at z
    omega
  have b : v.v*(f y).d=(f y).v*v.d := by
    have z := hv.2.2
    unfold gap at z
    omega
  have bridge : (u.v*v.d-v.v*u.d)*width (f x) (f y) =
      ((f x).v*(f y).d-(f y).v*(f x).d)*width u v := by
    unfold width
    rw [Int.sub_mul,Int.sub_mul]
    have aa : u.v*v.d*((f x).d*(f y).d)=(f x).v*(f y).d*(u.d*v.d) := by
      calc
        _ = (u.v*(f x).d)*(v.d*(f y).d) := by ac_rfl
        _ = _ := by rw [a]; ac_rfl
    have bb : v.v*u.d*((f x).d*(f y).d)=(f y).v*(f x).d*(u.d*v.d) := by
      calc
        _ = (v.v*(f y).d)*(u.d*(f x).d) := by ac_rfl
        _ = _ := by rw [b]; ac_rfl
    rw [aa,bb]
  have measure : ((f x).v*(f y).d-(f y).v*(f x).d)*width x y ≤
      width (f x) (f y)*(M*H) := by
    by_cases q : 0≤gap x y
    · have bnd : gap x y≤H := by unfold gap; omega
      have p := (h x y hu.1 hv.2.1 q).2
      have k := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left bnd hm) (Int.le_of_lt nfv)
      unfold gap at p
      have e : -((f y).v*(f x).d-(f x).v*(f y).d) =
          (f x).v*(f y).d-(f y).v*(f x).d := by omega
      rw [e] at p
      exact Int.le_trans p (by simpa only [gap,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using k)
    · have fwd : 0≤gap y x := by unfold gap at q ⊢; omega
      have bnd : gap y x≤H := hy
      have p := (h y x hv.1 hu.2.1 fwd).1
      have hxy : width y x=width x y := Int.mul_comm _ _
      have hf : width (f y) (f x)=width (f x) (f y) := Int.mul_comm _ _
      rw [hxy,hf] at p
      have k := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left bnd hm) (Int.le_of_lt nfv)
      exact Int.le_trans p (by simpa only [gap,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using k)
  have mult := Int.mul_le_mul_of_nonneg_right measure (Int.le_of_lt nuv)
  apply Int.le_of_mul_le_mul_right _ nfv
  change (width x y*(u.v*v.d-v.v*u.d))*width (f x) (f y) ≤
    (width u v*(M*H))*width (f x) (f y)
  calc
    _ = (((u.v*v.d-v.v*u.d)*width (f x) (f y))*width x y) := by ac_rfl
    _ = (((f x).v*(f y).d-(f y).v*(f x).d)*width x y)*width u v := by rw [bridge]; ac_rfl
    _ ≤ _ := by
      calc
        _ ≤ (width (f x) (f y)*(M*H))*width u v := mult
        _ = _ := by ac_rfl

theorem all_choices (f : Value → Value) (M : Int) (hm : 0≤M) (h : Rate f M)
    {p q : CoordinateStocks.Native} (same : CoordinateStocks.SameInterval p q)
    (A : ArbitraryTag.Table (Graph f) p) (B : ArbitraryTag.Table (Graph f) q) :
    let D := p.stock*q.stock
    let W := CoordinateStocks.finish p q-CoordinateStocks.start p q
    let H := A.h*q.stock+B.h*p.stock
    let u := CoordinateStocks.score p A.val*q.stock
    let v := CoordinateStocks.score q B.val*p.stock
    let err := W*((A.S*B.S)*(M*H));
    -err ≤ D*(B.S*u-A.S*v) ∧ D*(B.S*u-A.S*v) ≤ err :=
  ArbitraryTag.both (rate_lip f M hm h) same A B

#print axioms rate_lip
#print axioms all_choices
end DensityGraph
