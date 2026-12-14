import WindowAddition
set_option autoImplicit false
namespace BoundedGrid
open ModulusZone RelationalTail WindowAddition CoordinateStocks AdjacentSplice
open ArbitraryTag OverlayGeometry

def lo : Value := ⟨0,1,by decide⟩
def hi : Value := ⟨1,1,by decide⟩

-- The graph is interpreted through Sat. An odd denominator gives zero;
-- an odd numerator with even denominator gives one.
def G (x y : Value) :=
  ((∃ b : Int, x.d=2*b+1) ∧ y.v=0) ∨
  ((∃ a b : Int, x.v=2*a+1 ∧ x.d=2*b) ∧ y.v=y.d)

private theorem noMix {x u y v : Value} (e : Same x y)
    (l : (∃ b : Int, x.d=2*b+1) ∧ u.v=0)
    (r : (∃ a b : Int, y.v=2*a+1 ∧ y.d=2*b) ∧ v.v=v.d) : False := by
  obtain ⟨⟨d,hd⟩,_⟩ := l
  obtain ⟨⟨a,b,ha,hb⟩,_⟩ := r
  unfold Same at e
  rw [hd,ha,hb,Int.mul_left_comm x.v,Int.add_mul,Int.one_mul,Int.mul_assoc] at e
  omega

theorem unique {x u v : Value} (l : Sat G x u) (r : Sat G x v) : Same u v := by
  obtain ⟨p,s,h,px,su⟩ := l
  obtain ⟨q,t,g,qx,tv⟩ := r
  apply same_trans (show Same u s from su.symm)
  apply same_trans _ tv
  rcases h with h|h <;> rcases g with g|g
  · unfold Same;rw [h.2,g.2,Int.zero_mul,Int.zero_mul]
  · exact False.elim (noMix (same_trans px qx.symm) h g)
  · exact False.elim (noMix (same_trans qx px.symm) g h)
  · unfold Same;rw [h.2,g.2,Int.mul_comm]

theorem binary {x y : Value} (h : Sat G x y) : y.v=0 ∨ y.v=y.d := by
  obtain ⟨p,q,h,_,e⟩ := h
  unfold Same at e
  rcases h with h|h
  · left
    rw [h.2,Int.zero_mul] at e
    exact Int.eq_of_mul_eq_mul_right (a:=q.d) (Int.ne_of_gt q.pos) (e.symm.trans (Int.zero_mul _).symm)
  · right
    rw [h.2,Int.mul_comm] at e
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt q.pos) e.symm

theorem total (x : Value) : ∃ y, Sat G x y := by
  have aux (m : Nat) : ∀ z : Value, z.d=(m:Int) → ∃ y, Sat G z y := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro z hz
      by_cases hd : z.d%2=1
      · exact ⟨lo,includes (Or.inl ⟨⟨z.d/2,by omega⟩,rfl⟩)⟩
      by_cases hv : z.v%2=1
      · exact ⟨hi,includes (Or.inr ⟨⟨z.v/2,z.d/2,by omega,by omega⟩,rfl⟩)⟩
      have zp := z.pos
      let w : Value := ⟨z.v/2,z.d/2,by omega⟩
      obtain ⟨y,a,b,g,e,r⟩ := ih (m/2) (by omega) w (by dsimp [w];omega)
      have s : Same w z := by
        have d : z.d=2*w.d := by dsimp [w];omega
        have v : z.v=2*w.v := by dsimp [w];omega
        unfold Same
        rw [d,v,Int.mul_left_comm,Int.mul_assoc]
      exact ⟨y,a,b,g,same_trans e s,r⟩
  exact aux x.d.toNat x (by have := x.pos;omega)

def R := window G lo hi

theorem bounded {x : Value} {n : Nat} (h : R n x) : 0≤x.v ∧ x.v≤x.d := by
  obtain ⟨p,l,r,t,_,rfl⟩ := h
  have a : p.node 0=0 := by
    change p.node 0*1=0*p.stock at l
    simpa using l
  have b : p.node p.last=p.stock := by
    change p.node p.last*1=1*p.stock at r
    simpa using r
  let w := fun i => (p.node (i+1)-p.node i)*t.val i
  have total (m : Nat) (hm : m≤p.last) : 0≤roll w m ∧ roll w m≤p.node m*t.S := by
    induction m with
    | zero => simp [roll,a]
    | succ m ih =>
      obtain ⟨u,v⟩ := ih (Nat.le_of_succ_le hm)
      have e := p.ordered m hm
      have q := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt t.pos)
      have c : t.val m=0 ∨ t.val m=t.S := binary (t.valid m hm)
      rw [roll]
      unfold w at *
      rcases c with c|c
      · rw [c,Int.mul_zero,Int.add_zero];exact ⟨u,Int.le_trans v q⟩
      · rw [c,Int.sub_mul];constructor <;> omega
  change 0≤roll w p.last ∧ roll w p.last≤p.stock*t.S
  rw [←b]
  exact total _ (Nat.le_refl _)

def grid (m : Nat) (hm : 0<m) : Native :=
  ⟨2*(m:Int),by omega,m,fun i => 2*(i:Int),by intros; dsimp; omega⟩

def row (d : Nat) (j : Int) (hj : j=0 ∨ j=1) :
    Table (Sat G) (grid (2*d+1) (by omega)) where
  S := 1
  pos := by decide
  h := 2
  tag i := 2*Int.ofNat i+j
  val _ := j
  inside := by intros;dsimp [grid];constructor <;> omega
  mesh := by intros;dsimp [grid];omega
  valid := by
    intro i _
    rcases hj with rfl|rfl
    · refine ⟨⟨Int.ofNat i,((2*d+1:Nat):Int),by omega⟩,lo,
        Or.inl ⟨⟨Int.ofNat d,by dsimp;omega⟩,rfl⟩,?_,rfl⟩
      dsimp [Same,grid]
      rw [Int.add_zero,Int.mul_left_comm,Int.mul_assoc]
    · apply includes
      exact Or.inr ⟨⟨Int.ofNat i,Int.ofNat (2*d+1),rfl,rfl⟩,rfl⟩

theorem both (n : Nat) (j : Int) (hj : j=0 ∨ j=1) :
    ∃ x, R n x ∧ x.v=x.d*j := by
  let m := 2*(n+1)+1
  let p := grid m (by unfold m;omega)
  let T := row (n+1) j hj
  refine ⟨AdjacentSplice.read T,⟨p,?_,?_,T,?_,rfl⟩,?_⟩
  · dsimp [Same,left,lo,p,grid];simp
  · dsimp [Same,right,hi,p,grid];simp
  · change ((n:Int)+1)*2<2*(m:Int)
    unfold m;omega
  · let w := fun i => (2*Int.ofNat (i+1)-2*Int.ofNat i)*j
    have aux (i : Nat) : roll w i=2*Int.ofNat i*j := by
      induction i with
      | zero => simp [roll]
      | succ i ih =>
        rw [roll,ih]
        unfold w
        rw [Int.sub_mul]
        omega
    change roll w m=(2*Int.ofNat m*1)*j
    rw [Int.mul_one,aux]

theorem supply : Supply R := by
  intro n
  obtain ⟨x,h,_⟩ := both n 0 (.inl rfl)
  exact ⟨x,n,Nat.le_refl _,h⟩

theorem not_located : ¬(Lower R lo ∨ Upper R hi) := by
  rintro (⟨k,hk,n,t⟩|⟨k,hk,n,t⟩)
  · obtain ⟨x,h,e⟩ := both n 0 (.inl rfl)
    have q := pos hk (t x ⟨n,Nat.le_refl _,h⟩)
    simp [lo,e] at q
  · obtain ⟨x,h,e⟩ := both n 1 (.inr rfl)
    have q := pos hk (t x ⟨n,Nat.le_refl _,h⟩)
    simp [hi,e] at q

theorem not_cauchy : ¬Cauchy R :=
  fun h => not_located (located supply h (p:=lo) (q:=hi) (by decide))

#print axioms unique
#print axioms total
#print axioms binary
#print axioms bounded
#print axioms both
#print axioms supply
#print axioms not_located
#print axioms not_cauchy
end BoundedGrid
