import ContourSquare
set_option autoImplicit false
namespace CutB
open QuarterArcBridge ContourSquare
structure Grid where
 x : Nat → Int
 t : Nat → Int
 n : Nat
 d : Int
 H : Int
 pos : 0<d
 ends : x 0=0 ∧ x n=d
 cells : ∀ i, i<n → 0≤x i ∧ x i≤t i ∧ t i≤x (i+1) ∧ x (i+1)-x i≤H

def Fine (g : Grid) (c : Int) := c*g.H ≤ g.d

def uniform (c : Int) (hc : 0<c) : Grid where
 x := fun i => i
 t := fun i => i
 n := c.toNat
 d := c
 H := 1
 pos := hc
 ends := ⟨rfl,Int.toNat_of_nonneg (Int.le_of_lt hc)⟩
 cells := by
   intro i _
   refine ⟨Int.ofNat_nonneg i,Int.le_refl _,Int.le_add_one (Int.le_refl _),?_⟩
   change (i:Int)+1-i≤1
   rw [Int.add_comm,Int.add_sub_cancel]; exact Int.le_refl _

theorem arbitrarilyFine (c : Int) (hc : 0<c) : ∃ g : Grid, Fine g c :=
 ⟨uniform c hc,by change c*1≤c; rw [Int.mul_one]; exact Int.le_refl _⟩

def Arc (g : Grid) (D N : Int) := 0<D ∧ ∃ v, N=total v g.n ∧
 ∀ i, i<g.n → ContourArcBand.cellDen g.d (g.x i) (g.t i) (g.x (i+1))*v i =
 ContourImaginary.actual g.d (g.x i) (g.t i) (g.x (i+1))*D

def Square (g : Grid) (D N : Int) := ∃ W, 0<W ∧ D=2*g.d*W ∧ ∃ v, N=total v g.n ∧
 ∀ i, i<g.n → Pair g.d W (g.x i) (g.x (i+1)) (v i)

theorem uniqueTotal (n : Nat) (k h v w : Nat → Int) (R S : Int)
 (pos : ∀ i, i<n → 0<k i) (a : ∀ i, i<n → k i*v i=h i*R)
 (b : ∀ i, i<n → k i*w i=h i*S) : S*total v n=R*total w n := by
 rw [←total_scale,←total_scale]
 apply ArcTaggedGrid.total_congr
 intro i hi
 apply cancel_left _ _ _ (pos i hi)
 calc
  _ = (k i*v i)*S := by ac_rfl
  _ = (k i*w i)*R := by rw [a i hi,b i hi]; ac_rfl
  _ = _ := by ac_rfl

def Unique (F : Grid → Int → Int → Prop) :=
 ∀ g R V S Z, F g R V → F g S Z → S*V=R*Z

theorem ua : Unique Arc := by
 intro g R V S Z a b
 obtain ⟨_,v,rfl,h⟩ := a
 obtain ⟨_,w,rfl,j⟩ := b
 apply uniqueTotal _ _ _ _ _ _ _ _ h j
 intro i _
 exact Int.mul_pos (Int.mul_pos (ContourArcBand.den_pos _ _ g.pos)
   (ContourArcBand.den_pos _ _ g.pos)) (ContourArcBand.den_pos _ _ g.pos)

theorem us : Unique Square := by
 intro g R V S Z a b
 obtain ⟨P,_,rfl,v,rfl,h⟩ := a
 obtain ⟨Q,_,rfl,w,rfl,j⟩ := b
 let e := g.d
 let p := fun i => SquarePeriod.atEdge (e,g.x i) (e,g.x (i+1))
 let q := fun i => SquarePeriod.atEdge (e,-g.x (i+1)) (e,-g.x i)
 apply uniqueTotal g.n (fun i => (p i).2) (fun i => (p i).1.2+(q i).1.2)
 · intro i hi; exact (h i hi).1
 · intro i hi; exact (h i hi).2.2.2.trans (Int.mul_comm ..)
 · intro i hi; exact (j i hi).2.2.2.trans (Int.mul_comm ..)

def Pos (F : Grid → Int → Int → Prop) := ∀ g D N, F g D N → 0<D
theorem pa : Pos Arc := fun _ _ _ h => h.1
theorem ps : Pos Square := by
 intro g D N h
 obtain ⟨W,p,rfl,_⟩ := h
 exact Int.mul_pos (Int.mul_pos (by decide) g.pos) p

def Close (F G : Grid → Int → Int → Prop) := ∀ c, 0<c → ∀ x y,
 Fine x c → Fine y c → ∃ R V B Y, F x R V ∧ G y B Y ∧
 c*(B*V-R*Y)≤2*(R*B) ∧ c*(R*Y-B*V)≤2*(R*B)

theorem squeeze (c d e H K R W V Y : Int) (hc : 0<c) (hd : 0<d) (he : 0<e)
 (hr : 0<R) (hw : 0<W) (fx : c*H≤d) (fy : c*K≤e)
 (lo : -(R*((2*e*W)*H+d*(K*W)))≤((2*e*W)*V-R*Y)*d)
 (hi : ((2*e*W)*V-R*Y)*d≤R*((2*e*W)*H+d*(K*W))) :
 c*((2*e*W)*V-R*Y)≤2*(R*(2*e*W)) ∧ c*(R*Y-(2*e*W)*V)≤2*(R*(2*e*W)) := by
 have a := Int.mul_le_mul_of_nonneg_right fx (Int.le_of_lt (Int.mul_pos hr (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) he) hw)))
 have b := Int.mul_le_mul_of_nonneg_right fy (Int.le_of_lt (Int.mul_pos hr (Int.mul_pos hd hw)))
 have h₁ := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hc)
 have h₂ := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hc)
 have t := Int.le_of_lt (Int.mul_pos hr (Int.mul_pos hd (Int.mul_pos he hw)))
 have twice (z : Int) : 2*z=z+z := by omega
 constructor <;> apply Int.le_of_mul_le_mul_right _ hd <;>
   simp only [twice,Int.neg_mul,Int.mul_neg,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at a b h₁ h₂ t ⊢ <;> omega

theorem close : Close Arc Square := by
 intro c hc x y fx fy
 obtain ⟨R,W,hr,hw,v,s,hv,hs,lo,hi⟩ := actual_cross x.x x.t y.x x.n y.n x.d y.d x.H y.H
   x.pos y.pos x.ends y.ends x.cells (by intro i hi; obtain ⟨a,b,k,l⟩ := y.cells i hi; exact ⟨a,Int.le_trans b k,l⟩)
 exact ⟨R,total v x.n,2*y.d*W,total s y.n,⟨hr,v,rfl,hv⟩,⟨W,hw,rfl,s,rfl,hs⟩,
   squeeze _ _ _ _ _ _ _ _ _ hc x.pos y.pos hr hw fx fy lo hi⟩

-- p=a/b; m*(b*N-a*D)≥D means N/D≥p+1/(m*b).
def Lower (F : Grid → Int → Int → Prop) (a b : Int) := ∃ m c : Int, 0<m ∧ 0<c ∧
 ∀ g, Fine g c → ∀ D N, F g D N → D≤m*(b*N-a*D)

theorem transferNum (m a b R V B Y : Int) (hr : 0<R) (hb : 0<B)
 (margin : R≤m*(b*V-a*R)) (bound : (4*m*b)*(B*V-R*Y)≤2*(R*B)) :
 B≤(2*m)*(b*Y-a*B) := by
 have x := Int.mul_le_mul_of_nonneg_right margin (Int.le_of_lt hb)
 have twice (z : Int) : 2*z=z+z := by omega
 have four (z : Int) : 4*z=z+z+z+z := by omega
 apply Int.le_of_mul_le_mul_right _ hr
 simp only [four,twice,Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_assoc,
   Int.mul_comm,Int.mul_left_comm] at bound x ⊢
 omega

theorem replaceNum (k a b B Y D N : Int) (hb : 0<B) (hd : 0<D)
 (eq : D*Y=B*N) (margin : B≤k*(b*Y-a*B)) : D≤k*(b*N-a*D) := by
 have h := Int.mul_le_mul_of_nonneg_left margin (Int.le_of_lt hd)
 have e := congrArg (fun i : Int => (k*b)*i) eq
 apply Int.le_of_mul_le_mul_right _ hb
 dsimp only at e
 simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h e ⊢
 omega

theorem transfer {F G} (closeFG : Close F G) (posF : Pos F) (posG : Pos G)
 (uniq : Unique G) (a b : Int) (hb : 0<b) : Lower F a b → Lower G a b := by
 rintro ⟨m,k,hm,hk,good⟩
 let c := 4*m*b
 have hc : 0<c := Int.mul_pos (Int.mul_pos (by decide) hm) hb
 refine ⟨2*m,c,Int.mul_pos (by decide) hm,hc,?_⟩
 intro y hy D N read
 let x := uniform (k+c) (by omega)
 have fx : Fine x c := by change _*1≤k+c; rw [Int.mul_one]; omega
 have fk : Fine x k := by change _*1≤k+c; rw [Int.mul_one]; omega
 obtain ⟨R,V,B,Y,ar,sq,h,_⟩ := closeFG c hc x y fx hy
 exact replaceNum _ _ _ _ _ _ _ (posG _ _ _ sq) (posG _ _ _ read)
   (uniq _ _ _ _ _ sq read) (transferNum _ _ _ _ _ _ _ (posF _ _ _ ar) (posG _ _ _ sq)
       (good x fk R V ar) h)

theorem flip {F G} (h : Close F G) : Close G F := by
 intro c hc x y fx fy
 obtain ⟨R,V,B,Y,t,s,l,u⟩ := h c hc y x fy fx
 refine ⟨B,Y,R,V,s,t,?_,?_⟩ <;> rw [Int.mul_comm B R] <;> assumption

def Neg (F : Grid → Int → Int → Prop) := fun g D N => F g D (-N)
def Upper (F : Grid → Int → Int → Prop) (a b : Int) := Lower (Neg F) (-a) b
theorem np {F} (p : Pos F) : Pos (Neg F) := fun g d n h => p g d (-n) h
theorem nu {F} (u : Unique F) : Unique (Neg F) := by
 intro g R V S Z r s
 have h := u g R (-V) S (-Z) r s
 simp only [Int.mul_neg,Int.neg_inj] at h
 exact h
theorem nc {F G} (h : Close F G) : Close (Neg F) (Neg G) := by
 intro c hc x y fx fy
 obtain ⟨R,V,B,Y,r,s,l,u⟩ := h c hc x y fx fy
 refine ⟨R,-V,B,-Y,by simpa [Neg] using r,by simpa [Neg] using s,?_,?_⟩
 · simpa only [Int.mul_neg,show ∀ z w : Int, -z - -w=w-z from fun z w => by omega] using u
 · simpa only [Int.mul_neg,show ∀ z w : Int, -z - -w=w-z from fun z w => by omega] using l

theorem actual_names (a b : Int) (hb : 0<b) :
 (Lower Arc a b ↔ Lower Square a b) ∧ (Upper Arc a b ↔ Upper Square a b) :=
 ⟨⟨transfer close pa ps us a b hb,transfer (flip close) ps pa ua a b hb⟩,
 ⟨transfer (nc close) (np pa) (np ps) (nu us) (-a) b hb,
   transfer (nc (flip close)) (np ps) (np pa) (nu ua) (-a) b hb⟩⟩

#print axioms actual_names
end CutB
