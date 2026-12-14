import ModulusZone
set_option autoImplicit false
namespace ModulusZone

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
  have d := v.pos
  let n := 2*(S*v.v)+v.d
  have a := Int.ediv_add_emod' n (2*v.d)
  have l := Int.emod_nonneg n (show 2*v.d≠0 by omega)
  have u := Int.emod_lt_of_pos n (show 0<2*v.d by omega)
  change tick S v*(2*v.d)+n%(2*v.d) = 2*(S*v.v)+v.d at a
  rw [Int.mul_left_comm] at a
  rw [Int.sub_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc]
  constructor <;> omega

-- Two independent quarter-tick allowances: center uncertainty, then
-- oscillation. x and y may themselves be approximants on different stocks.
theorem two_steps {S : Int} (hs : 0<S) {v x y : Value}
    (near : fineStep S v x) (osc : fineStep S x y) :
    InBand (output S hs v) y := by
  let p := 4*tick S v
  let z : Sample := ⟨p-2,p+2,4*S,1,by omega,by decide⟩
  let w : Sample := ⟨p-2-1,p+2+1,4*S,1,by omega,by decide⟩
  have b : Base z v := signed_tick S v
  have n : Near z v x := by simpa only [Near,z,Int.one_mul] using near
  have o : Near w x y := by simpa only [Near,w,Int.one_mul] using osc
  have e := inflate (show Base w x from inflate b n) o
  simp only [InBand,w,p,output,Int.add_mul,Int.sub_mul,Int.one_mul,
    Int.mul_assoc] at e ⊢
  constructor <;> omega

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
