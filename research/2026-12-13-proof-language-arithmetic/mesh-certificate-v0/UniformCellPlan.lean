import SignedOrderCore
import OrdinateStock
import ModulusZone
set_option autoImplicit false
namespace ModulusZone
open SignedOrderCore PairArithmetic

-- Nearest tick by signed Euclidean floor on the supplied rational name,
-- not by deciding the floor of an unknown completed real.
def tick (S : Int) (v : Value) := (2*(S*v.v)+v.d)/(2*v.d)
def fineStep (S : Int) (x y : Value) :=
  let t := 4*S*(y.v*x.d-x.v*y.d)
  let b := x.d*y.d;
  -b≤t ∧ t≤b

def output (S : Int) (hs : 0<S) (v : Value) : Sample :=
  ⟨tick S v,tick S v,S,1,hs,by decide⟩

theorem signed_tick (S : Int) (v : Value) :
    (4*tick S v-2)*v.d ≤ 4*S*v.v ∧ 4*S*v.v ≤ (4*tick S v+2)*v.d := by
  let p := tick S v
  let d := v.d
  let a := 2*(S*v.v)
  have h2 : (0:Int)<2 := positive 1
  have b := OrdinateStock.signedBand (a+d) (2*d) (mulPos h2 v.pos)
  change 2*d*p ≤ a+d ∧ a+d < 2*d*(p+1) at b
  have l := orderJoin b.1 (refl (-d))
  have u := orderJoin (weak b.2) (refl (-d))
  rw [asc a,inverse,Int.add_zero] at l u
  rw [distribute _ p 1,timesComm _ 1,Int.one_mul,asc (2*d*p),show 2*d + -d = d by
    change (1+1:Int)*d + -d = d
    rw [distributeLeft,Int.one_mul,asc,inverse,Int.add_zero]] at u
  have c := scale h2 l
  have e := scale h2 u
  rw [distribute, timesNeg,← slide, ←slide 2 2 d,slide (2*2) d p, timesComm d p] at c
  rw [distribute, ← slide 2 (2*d), ←slide 2 2 d,slide (2*2) d p,timesComm d p] at e
  dsimp only [a] at c e
  rw [←slide 2 2, ←slide _ S] at c e
  rw [subTimes,distributeLeft,slide 4 (tick S v) v.d]
  exact ⟨c,e⟩

-- Two independent quarter-tick allowances: center uncertainty, then
-- oscillation. x and y may themselves be approximants on different stocks.
theorem two_steps {S : Int} (hs : 0<S) {v x y : Value}
    (near : fineStep S v x) (osc : fineStep S x y) :
    InBand (output S hs v) y := by
  let p := 4*tick S v
  let z : Sample := ⟨p-2,p+2,4*S,1,mulPos (positive 3) hs,by decide⟩
  let w : Sample := ⟨p-2-1,p+2+1,4*S,1,mulPos (positive 3) hs,by decide⟩
  have b : Base z v := signed_tick S v
  have n : Near z v x := by simpa only [Near,z,Int.one_mul] using near
  have o : Near w x y := by simpa only [Near,w,Int.one_mul] using osc
  have e := inflate (show Base w x from inflate b n) o
  have lo : p-2-1-1=4*(tick S v-1) := by
    rw [timesSub,timesComm 4 1,Int.one_mul]
    change p+ -2+ -1+ -1 = p+ -4
    rw [asc,asc]
    rfl
  have up : p+2+1+1=4*(tick S v+1) := by
    rw [distribute,timesComm 4 1,Int.one_mul]
    change p+2+1+1 = p+4
    rw [asc,asc]
    rfl
  dsimp only [InBand,w] at e
  rw [lo,up,slide,slide 4 S,slide 4 (tick S v+1)] at e
  exact ⟨unscale (positive 3) e.1,unscale (positive 3) e.2⟩

-- A name need not furnish the SAME rational representative to both cells.
-- Strictly closer than a single product-stock tick rules out disjointness.
theorem close_cross {z w : Sample} {x y : Value}
    (l : InBand z x) (h : InBand w y)
    (close : z.Q*w.Q*(x.v*y.d-y.v*x.d)<x.d*y.d) :
    (z.L-z.E)*w.Q ≤ (w.U+w.E)*z.Q := by
  have a := Int.mul_le_mul_of_nonneg_left l.1
    (Int.le_of_lt (Int.mul_pos w.pos y.pos))
  have b := Int.mul_le_mul_of_nonneg_left h.2
    (Int.le_of_lt (Int.mul_pos z.pos x.pos))
  apply Int.le_of_not_gt
  intro rev
  have t := Int.mul_le_mul_of_nonneg_left
    (show (w.U+w.E)*z.Q+1≤(z.L-z.E)*w.Q by omega)
    (Int.le_of_lt (Int.mul_pos x.pos y.pos))
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one,
    Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] at a b t close
  omega

def stock (k : Int) := 6*k+1

theorem sample_cell {X : Type} (k : Int) (hk : 0<k) (s : X) (v : Value)
    (f : X → Value) (zone : X → Prop)
    (center : fineStep (stock k) v (f s))
    (modulus : ∀ x, zone x → fineStep (stock k) (f s) (f x)) :
    let z := output (stock k) (by unfold stock; omega) v
    3*k*((z.U+z.E)-(z.L-z.E)) < z.Q ∧
    ∀ x, zone x → InBand z (f x) := by
  refine ⟨?_, fun x h => two_steps _ center (modulus x h)⟩
  dsimp only [output, stock]
  rw [show ∀ p : Int, p+1-(p-1)=2 from fun p => by omega]
  omega

-- Uniform closed cells of width 1/N with strictly open radius 1/m.
def leftTag (N : Int) (h : 0<N) (i : Int) : Value := ⟨i,N,h⟩

theorem full_grid (f : Value → Value) (k m N : Int) (hk : 0<k)
    (hm : 0<m) (large : m<N)
    (read : Int → Value)
    (approx : ∀ i, 0≤i → i<N →
      fineStep (stock k) (read i) (f (leftTag N (by omega) i)))
    (modulus : ∀ u v : Value, 0≤u.v → v.v≤v.d → 0≤v.v*u.d-u.v*v.d →
      m*(v.v*u.d-u.v*v.d)<u.d*v.d → fineStep (stock k) (f u) (f v)) :
    ∀ i, 0≤i → i<N →
    let z := output (stock k) (by unfold stock;omega) (read i)
    3*k*((z.U+z.E)-(z.L-z.E))<z.Q ∧
    ∀ v : Value, i*v.d≤v.v*N → v.v*N≤(i+1)*v.d → InBand z (f v) := by
  intro i hi ti
  have localCert := sample_cell k hk (leftTag N (by omega) i) (read i) f
    (fun v => i*v.d≤v.v*N ∧ v.v*N≤(i+1)*v.d) (approx i hi ti) (by
      intro v h
      apply modulus
      · exact hi
      · apply Int.le_of_mul_le_mul_right _ (show 0<N by omega)
        have bound := Int.mul_le_mul_of_nonneg_right (show i+1≤N by omega) (Int.le_of_lt v.pos)
        rw [Int.mul_comm N v.d] at bound
        exact Int.le_trans h.2 bound
      · dsimp only [leftTag]; omega
      · dsimp only [leftTag]
        rw [Int.add_mul,Int.one_mul] at h
        exact Int.lt_of_le_of_lt
          (Int.mul_le_mul_of_nonneg_left (show v.v*N-i*v.d≤v.d by omega) (Int.le_of_lt hm))
          (Int.mul_lt_mul_of_pos_right large v.pos))
  exact ⟨localCert.1,fun v a b => localCert.2 v ⟨a,b⟩⟩

theorem name_cross {z w : Sample} {x y : Value}
    (l : InBand z x) (h : InBand w y)
    (close : let v := z.Q*w.Q*(x.v*y.d-y.v*x.d);
       -(x.d*y.d)<v ∧ v<x.d*y.d) : Cross z w := by
  refine ⟨close_cross l h close.2, close_cross h l ?_⟩
  have a := close.1
  rw [Int.mul_comm w.Q z.Q,Int.mul_comm y.d x.d,Int.mul_sub]
  rw [Int.mul_sub] at a
  omega

#print axioms name_cross
#print axioms full_grid
#print axioms signed_tick
#print axioms two_steps
#print axioms close_cross
#print axioms sample_cell
end ModulusZone
