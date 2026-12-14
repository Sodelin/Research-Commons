import CutB
set_option autoImplicit false
namespace CutB
open QuarterArcBridge ContourSquare ArcTaggedGrid
-- Bands include arbitrary endpoint grids / stocks, not just the uniform subfamily.
structure Band where
 x : Nat → Int
 s : Nat → Int
 n : Nat
 d : Int
 Q : Int
 hd : 0<d
 hQ : 0<Q
 ends : x 0=0 ∧ x n=d
 step : ∀ i, i<n → x i≤x (i+1)
 cert : ∀ i, i≤n → SpeedReceipt d Q (x i) (s i)
def Band.D (z : Band) := z.d*z.Q
def Band.L (z : Band) := lowArc z.x z.s z.n
def Band.U (z : Band) := highArc z.x z.s z.n
theorem Band.pos (z : Band) : 0<z.D := Int.mul_pos z.hd z.hQ
theorem Band.cross (z t : Band) : t.D*z.L≤z.D*t.U :=
 cross_independent _ _ _ _ _ _ _ _ _ _ z.hd t.hd z.hQ t.hQ z.ends.1 t.ends.1
  z.ends.2 t.ends.2 z.step t.step z.cert t.cert

theorem ownBand (g : Grid) (c : Int) (hc : 0<c) (fine : Fine g c) :
 ∃ z : Band, ∃ R V, Arc g R V ∧ R*z.L≤z.D*V ∧ z.D*V≤R*z.U ∧ c*(z.U-z.L)≤z.D := by
 obtain ⟨Q,hQ,u,v,ru,rv⟩ := stock g.x g.t g.n g.d g.pos
 let z : Band := ⟨insert g.x g.t, insert u v, 2*g.n,g.d,Q,g.pos,hQ,
   ⟨(at_even g.x g.t 0).trans g.ends.1,(at_even g.x g.t g.n).trans g.ends.2⟩,
   every_step _ _ _ (fun i hi => ⟨(g.cells i hi).2.1,(g.cells i hi).2.2.1⟩),
   every_receipt _ _ _ _ _ _ _ ru rv⟩
 obtain ⟨R,hR,val,h,l,p,w,_,_⟩ := calibrate g.x g.t u v z.x z.s g.n z.n g.d Q z.d z.Q g.H
    g.pos hQ z.hd z.hQ g.ends z.ends g.cells z.step ru rv z.cert
 refine ⟨z,R,total val g.n,⟨hR,val,rfl,h⟩,l,p,?_⟩
 exact Int.le_trans (Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt hc))
   (by rw [←Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right fine (Int.le_of_lt hQ))

-- Algebra for coarse strict endpoint -> eventual positive margin.
theorem forwardScalar (a b D C L l u R V : Int) (hp : 0<D) (hr : 0<R) (hc : 0<C)
 (hb : 0<b) (strict : a*D<b*L) (cross : C*L≤D*u)
 (width : (2*D*b)*(u-l)≤C) (reading : R*l≤C*V) : R≤(2*D)*(b*V-a*R) := by
 have s := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt strict) (Int.le_of_lt hc)
 have k := Int.mul_le_mul_of_nonneg_left cross (Int.le_of_lt hb)
 have d : C≤(2*D)*(b*l-a*C) := by
  have twice (x : Int) : 2*x=x+x := by omega
  simp only [twice,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_one,Int.mul_assoc,
    Int.mul_comm,Int.mul_left_comm] at s k width ⊢
  omega
 have dd := Int.mul_le_mul_of_nonneg_right d (Int.le_of_lt hr)
 have rr := Int.mul_le_mul_of_nonneg_left reading (Int.le_of_lt (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) hp) hb))
 apply Int.le_of_mul_le_mul_right _ hc
 simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at dd rr ⊢
 omega

theorem backwardScalar (a b m D L U R V : Int) (hr : 0<R) (hd : 0<D) (hm : 0<m) (hb : 0<b)
 (margin : R≤m*(b*V-a*R)) (width : (2*m*b)*(U-L)≤D) (read : D*V≤R*U) : a*D<b*L := by
 have mm := Int.mul_le_mul_of_nonneg_left margin (Int.le_of_lt hd)
 have rr := Int.mul_le_mul_of_nonneg_left read (Int.le_of_lt (Int.mul_pos hm hb))
 have ww := Int.mul_le_mul_of_nonneg_left width (Int.le_of_lt hr)
 have twice (x : Int) : 2*x=x+x := by omega
 have pos := Int.mul_pos hr hd
 apply Int.lt_of_mul_lt_mul_left (a:=m*R)
 · simp only [twice,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,
     Int.mul_left_comm] at mm rr ww pos ⊢
   omega
 · exact Int.le_of_lt (Int.mul_pos hm hr)

def EndpointLower (a b : Int) := ∃ z : Band, a*z.D<b*z.L
def EndpointUpper (a b : Int) := ∃ z : Band, b*z.U<a*z.D

theorem scalar_lower (a b : Int) (hb : 0<b) : EndpointLower a b ↔ Lower Arc a b := by
 constructor
 · rintro ⟨t,h⟩
   have hc := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) t.pos) hb
   refine ⟨2*t.D,2*t.D*b,Int.mul_pos (by decide) t.pos,hc,?_⟩
   intro g fg D N r
   obtain ⟨z,R,V,rv,l,_,w⟩ := ownBand g _ hc fg
   exact replaceNum _ _ _ _ _ _ _ rv.1 r.1 (ua _ _ _ _ _ rv r)
     (forwardScalar _ _ _ _ _ _ _ _ _ t.pos rv.1 z.pos hb h (t.cross z) w l)
 · rintro ⟨m,k,hm,hk,h⟩
   let c := 2*m*b
   have hc : 0<c := Int.mul_pos (Int.mul_pos (by decide) hm) hb
   let g := uniform (k+c) (Int.add_pos hk hc)
   have fc : Fine g c := by change c*1≤k+c; rw [Int.mul_one]; omega
   have fk : Fine g k := by change k*1≤k+c; rw [Int.mul_one]; omega
   obtain ⟨z,R,V,rv,_,u,w⟩ := ownBand g c hc fc
   exact ⟨z,backwardScalar _ _ _ _ _ _ _ _ rv.1 z.pos hm hb (h g fk R V rv) w u⟩

theorem scalar_upper (a b : Int) (hb : 0<b) : EndpointUpper a b ↔ Upper Arc a b := by
 constructor
 · rintro ⟨t,h⟩
   have hc := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) t.pos) hb
   refine ⟨2*t.D,2*t.D*b,Int.mul_pos (by decide) t.pos,hc,?_⟩
   intro g fg D N r
   obtain ⟨z,R,V,rv,_,u,w⟩ := ownBand g _ hc fg
   have rv' : Neg Arc g R (-V) := by simpa only [Neg,Int.neg_neg] using rv
   apply replaceNum _ _ _ _ _ _ _ rv.1 (np pa _ _ _ r) (nu ua _ _ _ _ _ rv' r)
   apply forwardScalar (-a) b t.D z.D (-t.U) (-z.U) (-z.L) R (-V) t.pos rv.1 z.pos hb
   · simpa only [Int.neg_mul,Int.mul_neg,Int.neg_lt_neg_iff] using h
   · simpa only [Int.mul_neg,Int.neg_le_neg_iff] using z.cross t
   · rwa [show -z.L - -z.U=z.U-z.L by omega]
   · simpa only [Int.mul_neg,Int.neg_le_neg_iff] using u
 · rintro ⟨m,k,hm,hk,h⟩
   let c := 2*m*b
   have hc : 0<c := Int.mul_pos (Int.mul_pos (by decide) hm) hb
   let g := uniform (k+c) (Int.add_pos hk hc)
   have fc : Fine g c := by change c*1≤k+c; rw [Int.mul_one]; omega
   have fk : Fine g k := by change k*1≤k+c; rw [Int.mul_one]; omega
   obtain ⟨z,R,V,rv,l,_,w⟩ := ownBand g c hc fc
   have rv' : Neg Arc g R (-V) := by simpa only [Neg,Int.neg_neg] using rv
   have s := backwardScalar (-a) b m z.D (-z.U) (-z.L) R (-V) rv.1 z.pos hm hb
      (h g fk R (-V) rv') (by rwa [show -z.L - -z.U=z.U-z.L by omega])
      (by simpa only [Int.mul_neg,Int.neg_le_neg_iff] using l)
   exact ⟨z,by simpa only [Int.neg_mul,Int.mul_neg,Int.neg_lt_neg_iff] using s⟩

theorem scalar_square (a b : Int) (hb : 0<b) :
 (EndpointLower a b ↔ Lower Square a b) ∧ (EndpointUpper a b ↔ Upper Square a b) :=
 ⟨(scalar_lower a b hb).trans (actual_names a b hb).1,
  (scalar_upper a b hb).trans (actual_names a b hb).2⟩

#print axioms scalar_lower
#print axioms scalar_upper
#print axioms scalar_square
end CutB
