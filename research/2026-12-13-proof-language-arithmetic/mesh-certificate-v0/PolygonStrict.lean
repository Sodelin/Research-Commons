import Bridge
import PolygonNames
import SignedReadoutNames
set_option autoImplicit false
namespace PolygonStrict
open Polygon Slit QuadraticNames DiamondStrict

def tailF (F : QuadraticNames.Family) : DiamondStrict.Family := fun k x R =>
  ∃ n : Nat, 2*k<(n:Int) ∧ F n x R

theorem cutoff {F : QuadraticNames.Family} (hp : positiveStock F) {a b : Int} (hb : 0<b) :
    (QuadraticNames.lower F a b ↔ Lower (tailF F) a b) ∧
    (QuadraticNames.upper F a b ↔ Upper (tailF F) a b) := by
  constructor <;> constructor
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k+m,by omega,?_⟩
    rintro x R ⟨n,p,f⟩
    have z := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤b by omega) (show (0:Int)≤k+m by omega)
    rw [Int.mul_one] at z
    have t := h n x R (by omega) f
    have d := Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact Int.lt_of_lt_of_le (hp n x R f) t : m*0 < m*(b*x-a*R)) (Int.le_of_lt hm)
    exact Int.le_trans t (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt d))
  · rintro ⟨m,hm,h⟩
    exact ⟨(2*(m*b)).toNat+1,m,hm,fun n x R hn f => h x R ⟨n,by omega,f⟩⟩
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k+m,by omega,?_⟩
    rintro x R ⟨n,p,f⟩
    have z := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤b by omega) (show (0:Int)≤k+m by omega)
    rw [Int.mul_one] at z
    have t := h n x R (by omega) f
    have d := Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact Int.lt_of_lt_of_le (hp n x R f) t : m*0 < m*(a*R-b*x)) (Int.le_of_lt hm)
    exact Int.le_trans t (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt d))
  · rintro ⟨m,hm,h⟩
    exact ⟨(2*(m*b)).toNat+1,m,hm,fun n x R hn f => h x R ⟨n,by omega,f⟩⟩

def target (w a b : Int) : Prop × Prop :=
  if 0<w then (SL a (b*w), SU a (b*w))
  else if w<0 then (SU (-a) (b*(-w)), SL (-a) (b*(-w)))
  else (a<0, 0<a)

theorem signed {F : QuadraticNames.Family} (ha : arbitrarilyFine F) (hp : positiveStock F)
    (hs : Sound (tailF F)) (w a b : Int) (hb : 0<b) :
    (QuadraticNames.lower (times F w) a b ↔ (target w a b).1) ∧
    (QuadraticNames.upper (times F w) a b ↔ (target w a b).2) := by
  have s : Supply (tailF F) := by
    intro k _
    obtain ⟨n,x,R,hn,f⟩ := ha ((2*k).toNat+1)
    exact ⟨x,R,n,by omega,f⟩
  unfold target
  split
  · rename_i p
    have h := Int.mul_pos hb p
    obtain ⟨l,u⟩ := transfer s hs a _ h
    rw [scale_lower,scale_upper]
    exact ⟨(cutoff hp h).1.trans l,(cutoff hp h).2.trans u⟩
  · rename_i p
    split
    · rename_i q
      have h := Int.mul_pos hb (show 0< -w by omega)
      obtain ⟨l,u⟩ := transfer s hs (-a) _ h
      have X := negative_lower F (-w) a b
      have Y := negative_upper F (-w) a b
      rw [Int.neg_neg] at X Y
      exact ⟨X.trans ((cutoff hp h).2.trans u),Y.trans ((cutoff hp h).1.trans l)⟩
    · have : w=0 := by omega
      subst w
      exact zero_tests F hp ha a b

theorem edge_mem (x : Nat → Pt) (m : Nat) : (E,N,N) ∈ borders x m := by
  induction m with
  | zero => simp [borders]
  | succ m ih => exact List.mem_cons_of_mem _ ih

def weight (x : Nat → Pt) (m : Nat) (im : Bool) := if im then path hit x m * 4 else 0

theorem polygon_signed {x : Nat → Pt} {m : Nat} (closed : x m=x 0)
    (guard : ∀ i, i<m → Edge (x i) (x (i+1))) :
    ∃ D : Int, 0<D ∧
      (∀ n : Nat, 0<n → ∃ R : Int, ∀ im : Bool, ∃ u v,
        pairedReadout x m D im n u v R) ∧
      ∀ (im : Bool) (a b : Int), 0<b →
        let P := left (pairedReadout x m D im)
        let T := target (weight x m im) a b
        (QuadraticNames.lower P a b ↔ T.1) ∧ (QuadraticNames.upper P a b ↔ T.2) := by
  obtain ⟨D,hd,s,g⟩ := polygon_names closed guard
  refine ⟨D,hd,s,?_⟩
  intro im a b hb
  let P := pairedReadout x m D im
  let F : QuadraticNames.Family := fun n z R =>
    (∃ u v, P n u v R) ∧ z=Polygon.q D R n true E N
  have pos : positiveStock F := by
    rintro n z R ⟨⟨u,v,p⟩,_⟩
    exact p.2.1
  have arb : arbitrarilyFine F := by
    intro k
    obtain ⟨R,h⟩ := s (k+1) (by omega)
    exact ⟨k+1,Polygon.q D R (k+1) true E N,R,by omega,h im,rfl⟩
  have snd : Sound (tailF F) := by
    rintro k z R hk ⟨n,t,⟨u,v,p⟩,rfl⟩
    exact Matched.sound hd k (Polygon.q D R n true E N) R hk ⟨p.2.1,n,p.1,t,p.2.2.2.1 (E,N,N) (edge_mem x m),rfl⟩
  have period (n : Nat) (u v R : Int) (p : P n u v R) :
      v = weight x m im * Polygon.q D R n true E N := by
    obtain ⟨_,_,_,r,_,e⟩ := p
    rw [e]
    cases im
    · rw [Diamond.real_zero hd (r (E,N,N) (edge_mem x m))]
      simp [weight]
    · rw [Diamond.period_four]
      simp [weight, Int.mul_assoc]
  have eq : right P = times F (weight x m im) := by
    funext n z R
    apply propext
    constructor
    · rintro ⟨u,p⟩
      exact ⟨Polygon.q D R n true E N,⟨⟨u,z,p⟩,rfl⟩,period _ _ _ _ p⟩
    · rintro ⟨_,⟨⟨u,v,p⟩,rfl⟩,rfl⟩
      rw [←period _ _ _ _ p]
      exact ⟨u,p⟩
  have hh := signed arb pos snd (weight x m im) a b hb
  rw [←eq] at hh
  exact ⟨(g im a b hb).1.trans hh.1,(g im a b hb).2.trans hh.2⟩

#print axioms polygon_signed
end PolygonStrict
