import EllipseOverlap
set_option autoImplicit false
namespace EllipseChord
variable {R a b M : Int}
def big (K : Int) (x : Param R) : Param (K*R) :=
  ⟨x.d,x.t,K*x.c,x.pos,by rw [Int.mul_assoc,x.norm,Int.mul_assoc]⟩
def dil (K : Int) (s : Vec) : Vec := ⟨K*s.x,K*s.y⟩

theorem dil_at {x y : Param R} {s : Vec} (K : Int) (h : At a b x y s) :
    At a b (big K x) (big K y) (dil K s) := by
  dsimp only [At,big,dil]
  rw [Int.mul_assoc K s.x,Int.mul_assoc K s.y,h.1,h.2,Int.mul_assoc K R,Int.mul_assoc K R]
  exact ⟨rfl,rfl⟩

theorem cross_stock (x y u v p : Param R) (s t l r w : Vec)
    (ha : sq a≤sq M) (hb : sq b≤sq M) (hm : 0≤M)
    (hs : At a b x y s) (ht : At a b u v t)
    (hl : At a b y p l) (hr : At a b v p r) (hw : At a b p p w)
    (xp : x.c≤p.c) (py : p.c≤y.c) (up : u.c≤p.c) (pv : p.c≤v.c)
    (A B L H : Int) (hR : 0<R) (hA : 0<A) (hB : 0<B) (hh : 0≤H)
    (lo : sq (R*L) ≤ sq A*(sq s.x+sq s.y))
    (hi : sq B*(sq t.x+sq t.y) ≤ sq (R*H)) :
    R*(B*L-A*H) ≤ A*B*(2*M*((y.c-x.c)+(v.c-u.c))) := by
  let K := A*B
  have mul {i j : Int} (h : i≤j) := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos hA hB))
  have left : sq (B*(R*L)) ≤ sq (dil K s).x + sq (dil K s).y := by
    have h := Int.mul_le_mul_of_nonneg_left lo (sq_nn B)
    simpa only [K,dil,sq_prod,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h
  have right : sq (dil K t).x + sq (dil K t).y ≤ sq (A*(R*H)) := by
    have h := Int.mul_le_mul_of_nonneg_left hi (sq_nn A)
    simpa only [K,dil,sq_prod,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h
  have pos := Int.mul_nonneg (Int.le_of_lt hA) (Int.mul_nonneg (Int.le_of_lt hR) hh)
  have h := overlap _ _ _ _ _ _ _ _ _ _ ha hb hm (dil_at K hs) (dil_at K ht)
    (dil_at K hl) (dil_at K hr) (dil_at K hw) (mul xp) (mul py) (mul up) (mul pv)
    _ _ pos left right
  simp only [K,big,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h ⊢
  omega
#print axioms cross_stock
end EllipseChord
