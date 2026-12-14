import EllipseScalar
set_option autoImplicit false
namespace EllipseChord

structure Param (R : Int) where
  d : Int
  t : Int
  c : Int
  pos : 0<d
  norm : c*d=R*t
structure Vec where
  x : Int
  y : Int
variable {R a b M : Int}
def At (a b : Int) (x y : Param R) (v : Vec) :=
  v.x*(Z x.d x.t*Z y.d y.t) = R*(2*a*Q x.d x.t y.d y.t) ∧
  v.y*(Z x.d x.t*Z y.d y.t) = R*(2*b*P x.d x.t y.d y.t)

def Close (s t : Vec) (r : Int) :=
  sq (s.x-t.x)+sq (s.y-t.y) ≤ sq r

theorem hop (x y z : Param R) (s t : Vec) (ha : sq a≤sq M) (hb : sq b≤sq M)
    (hs : At a b x y s) (ht : At a b y z t) :
    Close s t (2*M*(z.c-x.c)) := by
  let D := Z x.d x.t*Z y.d y.t*Z z.d z.t
  let k := x.d*z.d
  have dp (p : Param R) : 0<Z p.d p.t :=
    Int.lt_of_lt_of_le (Int.mul_pos p.pos p.pos) (z_lo _ _)
  have kp := Int.mul_pos x.pos z.pos
  have p := Int.mul_pos kp (Int.mul_pos (Int.mul_pos (dp x) (dp y)) (dp z))
  have dx : D*(s.x-t.x)=R*(2*a*DQ x.d x.t y.d y.t z.d z.t) := by
    have l := congrArg (fun q => q*Z z.d z.t) hs.1
    have r := congrArg (fun q => q*Z x.d x.t) ht.1
    simp only [D,DQ,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l r ⊢
    omega
  have dy : D*(s.y-t.y)=R*(2*b*DP x.d x.t y.d y.t z.d z.t) := by
    have l := congrArg (fun q => q*Z z.d z.t) hs.2
    have r := congrArg (fun q => q*Z x.d x.t) ht.2
    simp only [D,DP,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l r ⊢
    omega
  have dg : k*(z.c-x.c)=R*gap x.d x.t z.d z.t := by
    have l := congrArg (fun q => q*x.d) z.norm
    have r := congrArg (fun q => q*z.d) x.norm
    simp only [k,gap,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l r ⊢
    omega
  have h := Int.mul_le_mul_of_nonneg_left (variation a b M x.d x.t y.d y.t z.d z.t ha hb) (sq_nn R)
  unfold Close
  apply Int.le_of_mul_le_mul_left _ (show 0<sq (k*D) from Int.mul_pos p p)
  rw [sq_prod k D, Int.mul_assoc, Int.mul_add (sq D),←sq_prod,←sq_prod D,dx,dy]
  rw [Int.mul_right_comm (sq k) (sq D),←sq_prod k,Int.mul_left_comm k,dg]
  simpa only [k,D,sq_prod,Int.mul_add,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using h

theorem move (x y u v h E : Int)
    (hh : 0≤h) (he : 0≤E)
    (hu : sq u+sq v ≤ sq h)
    (hd : sq (x-u)+sq (y-v) ≤ sq E) : sq x+sq y ≤ sq (h+E) := by
  let r := x-u
  let s := y-v
  have ident : sq (r*u+s*v)+sq (r*v-s*u)=(sq r+sq s)*(sq u+sq v) := by
    simp only [sq,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have dot : r*u+s*v≤E*h := by
    have lim := mm (Int.add_nonneg (sq_nn r) (sq_nn s)) (Int.add_nonneg (sq_nn u) (sq_nn v)) hd hu
    change (sq r+sq s)*(sq u+sq v)≤_ at lim
    rw [←ident,←sq_prod] at lim
    have aux := sq_nn (r*v-s*u)
    have p := Int.mul_nonneg he hh
    apply Int.le_of_not_gt
    intro g
    have lt := Int.mul_lt_mul_of_pos_left g (Int.lt_of_le_of_lt p g)
    have le := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt g) p
    unfold sq at lim aux
    omega
  have ex : sq x+sq y = sq r+sq s + (sq u+sq v) + 2*(r*u+s*v) := by
    simp only [r,s,sq,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
      show (2:Int)=1+1 by rfl,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one]
    omega
  have eh : sq (h+E) = sq E+sq h+2*(E*h) := by
    simp only [sq,Int.add_mul,Int.mul_add,Int.mul_comm,show (2:Int)=1+1 by rfl,Int.one_mul,Int.mul_one]
    omega
  change sq r+sq s ≤ sq E at hd
  omega

theorem flipClose {s t : Vec} {r : Int} (h : Close s t r) : Close t s r := by
  have f (x y : Int) : sq (x-y)=sq (y-x) := by
    rw [show x-y= -(y-x) by omega]
    simp only [sq, Int.neg_mul, Int.mul_neg,Int.neg_neg]
  unfold Close
  rw [f t.x, f t.y]; exact h

theorem transport {s t : Vec} {h r : Int} (hc : Close s t r)
    (hr : 0≤r) (hh : 0≤h) (hu : sq t.x+sq t.y ≤ sq h) :
    sq s.x+sq s.y ≤ sq (h+r) := move _ _ _ _ _ _ hh hr hu hc

theorem overlap (x y u v p : Param R) (s t l r w : Vec)
    (ha : sq a≤sq M) (hb : sq b≤sq M) (hm : 0≤M)
    (hs : At a b x y s) (ht : At a b u v t)
    (hl : At a b y p l) (hr : At a b v p r) (hw : At a b p p w)
    (xp : x.c≤p.c) (py : p.c≤y.c) (up : u.c≤p.c) (pv : p.c≤v.c)
    (L H : Int) (hh : 0≤H) (lo : sq L ≤ sq s.x+sq s.y) (hi : sq t.x+sq t.y ≤ sq H) :
    L ≤ H + 2*M*((y.c-x.c)+(v.c-u.c)) := by
  have pos (i j : Int) (e : i≤j) : 0≤2*M*(j-i) :=
    Int.mul_nonneg (by omega) (by omega)
  have rev (i j : Int) (s t : Vec) (h : Close s t (2*M*(i-j))) :
      Close s t (2*M*(j-i)) := by
    unfold Close
    rw [show j-i= -(i-j) by omega, Int.mul_neg]
    simpa only [Close,sq,Int.neg_mul,Int.mul_neg,Int.neg_neg] using h
  have ix := pos _ _ xp
  have iy := pos _ _ py
  have iu := pos _ _ up
  have iv := pos _ _ pv
  have A := transport (flipClose (hop u v p t r ha hb ht hr)) iu hh hi
  have B := transport (flipClose (rev _ _ _ _ (hop v p p r w ha hb hr hw))) iv (by omega) A
  have C := transport (rev _ _ _ _ (hop y p p l w ha hb hl hw)) iy (by omega) B
  have F := scalar _ _ _ _ _ _ _ (by omega) ix lo C (hop x y p s l ha hb hs hl)
  simp only [Int.mul_add,Int.mul_sub] at F ⊢
  omega

#print axioms hop
#print axioms overlap
end EllipseChord
