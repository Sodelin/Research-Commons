import SquareClip
set_option autoImplicit false
namespace SquareClip
open Strict ComplexNames SquareUnmatched

theorem relax {k X Y r : Int} (p : side (2*k) X Y r) : side k X Y r := by
  obtain ⟨hr,x,t,u,v,n,d,H,hd,f,e,s,c,g,h⟩ := p
  rw [Int.mul_assoc] at f
  exact ⟨hr,x,t,u,v,n,d,H,hd,by omega,e,s,c,g,h⟩

theorem extract {a b r m d L U Y : Int} (hm : 0<m) (hr : 0<r) (hd : 0<d)
    (cmp : 2*(m*b)*(d*Y-U*r)<r*d) (width : 2*(m*b)*(U-L)<d)
    (given : r≤m*(b*Y-a*r)) : a*d<b*L := by
  apply Int.lt_of_not_ge
  intro no
  have w := Int.mul_lt_mul_of_pos_right width hr
  have g := Int.mul_le_mul_of_nonneg_left given (Int.le_of_lt hd)
  have j := Int.mul_le_mul_of_nonneg_right no (Int.le_of_lt (Int.mul_pos hm hr))
  simp only [show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,Int.mul_add,Int.add_mul,
    Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at w g j cmp
  omega

theorem encode {a b r d L Y : Int} (hr : 0<r) (hd : 0<d)
    (cmp : 2*d*b*(L*r-d*Y)<r*d) (given : a*d<b*L) :
    r≤2*d*(b*Y-a*r) := by
  have j := Int.mul_le_mul_of_nonneg_right (show 1≤b*L-a*d by omega) (Int.le_of_lt (Int.mul_pos hd hr))
  apply Int.le_of_mul_le_mul_left _ hd
  simp only [show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,Int.mul_add,Int.add_mul,
    Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at cmp j ⊢
  omega

theorem names (p : RatProbe) : Names side p := by
  refine ⟨real_name _ _ p.pos,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨m,hm,c⟩
    have k := Int.mul_pos (show (0:Int)<2 by decide) (Int.mul_pos hm p.pos)
    obtain ⟨X,Y,r,h⟩ := supply _ k
    obtain ⟨v,s,a⟩ := arc_sup _ k
    obtain ⟨_,z,_,_,w⟩ := arc_sound _ _ _ k a
    refine ⟨z,?_⟩
    change p.a*z.D<z.L*p.b
    rw [Int.mul_comm z.L]
    exact extract hm h.1 z.pos (guard k h z).2 w (c _ _ ⟨X,relax h⟩)
  · rintro ⟨z,l⟩
    have m := Int.mul_pos (show (0:Int)<2 by decide) z.pos
    refine ⟨_,m,?_⟩
    rintro Y r ⟨X,h⟩
    change p.a*z.D<z.L*p.b at l
    rw [Int.mul_comm z.L] at l
    exact encode h.1 z.pos (guard (Int.mul_pos m p.pos) h z).1 l
  · rintro ⟨m,hm,c⟩
    have k := Int.mul_pos (show (0:Int)<2 by decide) (Int.mul_pos hm p.pos)
    obtain ⟨X,Y,r,h⟩ := supply _ k
    obtain ⟨v,s,a⟩ := arc_sup _ k
    obtain ⟨_,z,_,_,w⟩ := arc_sound _ _ _ k a
    have g := (guard k h z).1
    have j := c _ _ ⟨X,relax h⟩
    have f := extract (a:=-p.a) (Y:=-Y) (U:=-z.L) (L:=-z.U) (b:=p.b) hm h.1 z.pos
      (by rw [Int.mul_neg,Int.neg_mul,show -(z.D*Y)- -(z.L*r)=z.L*r-z.D*Y by omega];exact g)
      (by rw [show -z.L- -z.U=z.U-z.L by omega];exact w)
      (by rw [Int.mul_neg,Int.neg_mul,show -(p.b*Y)- -(p.a*r)=p.a*r-p.b*Y by omega];exact j)
    rw [Int.neg_mul,Int.mul_neg] at f
    refine ⟨z,?_⟩
    change z.U*p.b<p.a*z.D
    rw [Int.mul_comm z.U];omega
  · rintro ⟨z,l⟩
    have m := Int.mul_pos (show (0:Int)<2 by decide) z.pos
    refine ⟨_,m,?_⟩
    rintro Y r ⟨X,h⟩
    have g := (guard (Int.mul_pos m p.pos) h z).2
    change z.U*p.b<p.a*z.D at l
    rw [Int.mul_comm z.U] at l
    have f := encode (a:=-p.a) (Y:=-Y) (L:=-z.U) (b:=p.b) h.1 z.pos
      (by rw [Int.neg_mul,Int.mul_neg,show -(z.U*r)- -(z.D*Y)=z.D*Y-z.U*r by omega];exact g)
      (by rw [Int.neg_mul,Int.mul_neg];omega)
    rw [Int.mul_neg,Int.neg_mul,show -(p.b*Y)- -(p.a*r)=p.a*r-p.b*Y by omega] at f
    exact f
#print axioms names
end SquareClip
