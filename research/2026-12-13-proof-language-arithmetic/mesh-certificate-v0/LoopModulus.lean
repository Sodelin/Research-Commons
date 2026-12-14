import FullLoop
set_option autoImplicit false
namespace FullLoop
open ComplexNames

def within (a b x r u s : Int) : Prop :=
  -(a*(r*s))<b*(s*x-r*u) ∧ b*(s*x-r*u)<a*(r*s)

theorem add_within {a b x r u s y t v w : Int}
    (hr : 0<r) (hs : 0<s) (ht : 0<t) (hw : 0<w)
    (h : within a b x r u s) (g : within a b y t v w) :
    within (a+a) b (x*t+y*r) (r*t) (u*w+v*s) (s*w) := by
  obtain ⟨l,j⟩ := h
  obtain ⟨m,n⟩ := g
  have L := Int.mul_lt_mul_of_pos_right l (Int.mul_pos ht hw)
  have J := Int.mul_lt_mul_of_pos_right j (Int.mul_pos ht hw)
  have M := Int.mul_lt_mul_of_pos_right m (Int.mul_pos hr hs)
  have N := Int.mul_lt_mul_of_pos_right n (Int.mul_pos hr hs)
  unfold within
  simp only [Int.neg_mul,Int.mul_neg,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at L J M N ⊢
  constructor <;> omega

def JointBound (P Q : Joint) (k m a b : Int) : Prop :=
  ∀ x y r u v s, P k x y r → Q m u v s →
  0<r ∧ 0<s ∧ u=0 ∧ within a k x r u s ∧ within b (k*m) y r v s

theorem double_bound {P Q : Joint} {k m a b : Int} (h : JointBound P Q k m a b) :
    JointBound (plus P P) (plus Q Q) k m (a+a) (b+b) := by
  rintro _ _ _ _ _ _ ⟨x,y,r,x',y',t,p,p',rfl,rfl,rfl⟩ ⟨u,v,s,u',v',w,q,q',rfl,rfl,rfl⟩
  obtain ⟨hr,hs,z,j,f⟩ := h _ _ _ _ _ _ p q
  obtain ⟨ht,hw,z',j',f'⟩ := h _ _ _ _ _ _ p' q'
  exact ⟨Int.mul_pos hr ht,Int.mul_pos hs hw,by rw [z,z',Int.zero_mul,Int.zero_mul,Int.zero_add],
    add_within hr hs ht hw j j',add_within hr hs ht hw f f'⟩

-- Raw loops, no normalization; all eight grids and reading stocks independent.
theorem full_bound {k m : Int} (hk : 0<k) (hm : 0<m) :
    JointBound (loop arcAt) (loop sqAt) k m 8 (4*(k+m)) := by
  have one : JointBound arc sq k m 2 (k+m) := by
    intro x y r u v s p q
    obtain ⟨hr,hs,z,j,f⟩ := joint_modulus hk hm p q
    rw [Int.mul_comm (r*s) (k+m)] at f
    exact ⟨hr,hs,z,j,f⟩
  simp only [loop,arc_eq,sq_eq]
  rw [show 4*(k+m)=((k+m)+(k+m))+((k+m)+(k+m)) by omega]
  exact double_bound (double_bound one)

#print axioms full_bound
end FullLoop
