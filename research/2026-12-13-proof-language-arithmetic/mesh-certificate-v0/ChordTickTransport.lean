import ChordTriangle
set_option autoImplicit false
namespace EllipseChord
def minus (u v : Vec) : Vec := (u.1-v.1,u.2-v.2)
def Tick (u : Vec) (q l : Int) : Prop :=
  0≤l ∧ sq l≤sq q*norm2 u ∧ sq q*norm2 u≤sq (l+1)

theorem rejoin (u v : Vec) : plus v (minus u v)=u := by
  apply Prod.ext <;> simp only [plus,minus] <;> omega

theorem symmetric_norm (u v : Vec) : norm2 (minus u v)=norm2 (minus v u) := by
  have h (a b : Int) : sq (a-b)=sq (b-a) := by
    rw [show a-b= -(b-a) by omega]
    simp only [sq,Int.mul_neg,Int.neg_mul,Int.neg_neg]
  simp only [norm2,minus,h u.1 v.1,h u.2 v.2]

-- If one upper receipt controls the vector difference, two unit-width
-- root brackets on the same stock can disagree by at most it plus one
-- rounding tick, no positive lower bound on either speed required.
theorem lower_tick_transport (u v : Vec) (q l m w : Int)
    (hL : Tick u q l) (hM : Tick v q m) (hw : 0≤w)
    (hn : sq q*norm2 (minus u v)≤sq w) :
    -(w+1)≤l-m ∧ l-m≤w+1 := by
  obtain ⟨hl,ll,lu⟩ := hL
  obtain ⟨hm,ml,mu⟩ := hM
  have lpos := Int.add_nonneg hl (show (0:Int)≤1 by decide)
  have mpos := Int.add_nonneg hm (show (0:Int)≤1 by decide)
  have h := triangle_upper v (minus u v) q (m+1) w mpos hw mu hn
  rw [rejoin] at h
  have up := square_order (Int.add_nonneg mpos hw) (Int.le_trans ll h)
  have hn' : sq q*norm2 (minus v u)≤sq w := by rwa [←symmetric_norm u v]
  have h' := triangle_upper u (minus v u) q (l+1) w lpos hw lu hn'
  rw [rejoin] at h'
  have dn := square_order (Int.add_nonneg lpos hw) (Int.le_trans ml h')
  exact ⟨by omega,by omega⟩

#print axioms rejoin
#print axioms symmetric_norm
#print axioms lower_tick_transport
end EllipseChord
