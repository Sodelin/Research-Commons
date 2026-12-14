import WindowCauchy
import WindowSlope
set_option autoImplicit false
namespace WindowOscillation
open CoordinateStocks ModulusZone OverlayGeometry SignedOrderCore PairArithmetic
open AdjacentSplice WindowAddition ArbitraryTag RelationalTail

variable {G : Value → Value → Prop} {a b : Value} {p q : Native} {j : Int}

def InWindow (x : Value) (a b : Value) :=
  WindowSlope.le a x ∧ WindowSlope.le x b

def Uniform (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ m : Nat, ∀ x y u v : Value,
    InWindow x a b → InWindow y a b → Sat G x u → Sat G y v →
    ¬ Sep (Int.ofNat m+1) x y → ¬ Sep (Int.ofNat m+1) y x →
    j*(u.v*v.d-v.v*u.d) ≤ u.d*v.d

theorem one_sided (h : SameInterval p q)
    (A : Table (Sat G) p) (B : Table (Sat G) q)
    (overlaps : ∀ i, i<p.last → ∀ l, l<q.last →
      0 < mass (lift p q) (liftOther p q h) i l →
      j*(A.val i*B.S-B.val l*A.S) ≤ A.S*B.S) :
    let W := finish p q-start p q
    let u := CoordinateStocks.score p A.val*q.stock
    let v := CoordinateStocks.score q B.val*p.stock
    j*(B.S*u-A.S*v) ≤ W*(A.S*B.S) := by
  let E := A.S*B.S
  have main : WindowGeometry.score (lift p q) (fun i => j*B.S*A.val i+0) ≤
      WindowGeometry.score (liftOther p q h) (fun l => j*A.S*B.val l+E) := by
    apply WindowGeometry.transport
    intro i hi l hl ov
    have z := overlaps i hi l hl ov
    rw [timesSub,timesComm (A.val i) B.S,timesComm (B.val l) A.S,←slide,←slide] at z
    have zz := orderJoin z (refl (j*A.S*B.val l))
    rw [Int.sub_eq_add_neg,asc,comm (-(j*A.S*B.val l)),inverse,Int.add_zero,comm E] at zz
    rw [Int.add_zero]
    exact zz
  rw [affine,affine,scale_score,scale_score_other,Int.mul_zero,Int.add_zero] at main
  dsimp only [E] at main ⊢
  rw [timesSub,←slide _ B.S,←slide _ A.S]
  have z := orderJoin main (refl (-(j*A.S*(CoordinateStocks.score q B.val*p.stock))))
  rw [comm (j * A.S * (score q B.val * p.stock)), asc, inverse, Int.add_zero] at z
  rw [Int.sub_eq_add_neg]
  exact z

-- Scaling removes the width factor, independently of mesh denominators.
theorem scaled_error {D E S W N z k j : Int}
    (d : 0<D) (e : 0<E) (s : 0<S) (k0 : 0<k) (j0 : 0<j)
    (width : E*W=D*N) (localBound : j*z≤W*S) (budget : k*N<E*j) :
    k*z<D*S := by
  have p := scale k0 (scale e localBound)
  have q := ltScale s (ltScale d budget)
  rw [timesComm S (D*(k*N)),timesComm S (D*(E*j))] at q
  have lhs : k*(E*(j*z))=(E*j)*(k*z) := by
    rw [←slide E j, switch]
  have rhs : k*(E*(W*S))=(D*(k*N))*S := by
    rw [←slide E W,width,←slide k (D*N),switch k D]
  rw [lhs,rhs] at p
  have endp : D*(E*j)*S=(E*j)*(D*S) := by rw [timesComm D (E*j),slide]
  rw [endp] at q
  exact ltUnscale (mulPos e j0) (weakStrict p q)


private theorem mono (p : Native) {i l : Nat} (a : i≤l) (b : l≤p.last) :
    p.node i≤p.node l := by
  induction l with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ l ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)

private theorem tag_inside (A : Table (Sat G) p) (pa : Same (left p) a)
    (pb : Same (right p) b) {i : Nat} (hi : i<p.last) :
    InWindow ⟨A.tag i,p.stock,p.stockPos⟩ a b := by
  change p.node 0*a.d=a.v*p.stock at pa
  change p.node p.last*b.d=b.v*p.stock at pb
  constructor
  · change a.v*p.stock≤A.tag i*a.d
    rw [←pa]
    exact rightScale a.pos (tri (mono p (Nat.zero_le i) (Nat.le_of_lt hi)) (A.inside i hi).1)
  · change A.tag i*b.d≤b.v*p.stock
    rw [←pb]
    exact rightScale b.pos (tri (A.inside i hi).2 (mono p hi (Nat.le_refl _)))

private theorem clipped {m n : Nat} (eq : Int.ofNat n+1=(Int.ofNat m+1)+(Int.ofNat m+1))
    (A : Table (Sat G) p) (B : Table (Sat G) q)
    (ha : (Int.ofNat n+1)*A.h<p.stock) (hb : (Int.ofNat n+1)*B.h<q.stock) :
    (Int.ofNat m+1)*(A.h*q.stock+B.h*p.stock)<p.stock*q.stock := by
  rw [eq,distributeLeft] at ha hb
  have l := ltScale q.stockPos ha
  have r := ltScale p.stockPos hb
  simp only [distribute,slide] at l r
  rw [timesComm q.stock p.stock] at l
  rw [switch q.stock (Int.ofNat m+1),timesComm q.stock A.h] at l
  rw [switch p.stock (Int.ofNat m+1),timesComm p.stock B.h] at r
  rw [distribute]
  omega

private theorem overlap_near {m n : Nat} (h : SameInterval p q)
    (A : Table (Sat G) p) (B : Table (Sat G) q)
    (ha : (Int.ofNat n+1)*A.h<p.stock) (hb : (Int.ofNat n+1)*B.h<q.stock)
    (eq : Int.ofNat n+1=(Int.ofNat m+1)+(Int.ofNat m+1))
    {i l : Nat} (hi : i<p.last) (hl : l<q.last)
    (ov : 0 < mass (lift p q) (liftOther p q h) i l) :
    let x : Value := ⟨A.tag i,p.stock,p.stockPos⟩
    let y : Value := ⟨B.tag l,q.stock,q.stockPos⟩
    ¬ Sep (Int.ofNat m+1) x y ∧ ¬ Sep (Int.ofNat m+1) y x := by
  have hv := WindowGeometry.left_witness ov
  have ca := hv.1
  have cb := hv.2.1
  have cc := hv.2.2.1
  have cd := hv.2.2.2
  dsimp only [lift,liftOther] at ca cb cc cd
  have i1 := rightScale q.stockPos (A.inside i hi).1
  have i2 := rightScale q.stockPos (A.inside i hi).2
  have j1 := rightScale p.stockPos (B.inside l hl).1
  have j2 := rightScale p.stockPos (B.inside l hl).2
  have mi := rightScale q.stockPos (A.mesh i hi)
  have mj := rightScale p.stockPos (B.mesh l hl)
  rw [subTimes] at mi mj
  have dist : A.tag i*q.stock-B.tag l*p.stock ≤ A.h*q.stock+B.h*p.stock ∧
      B.tag l*p.stock-A.tag i*q.stock ≤ A.h*q.stock+B.h*p.stock := by
    constructor <;> omega
  have csmall := clipped eq A B ha hb
  constructor
  · intro bad
    change p.stock*q.stock ≤ (Int.ofNat m+1)*(B.tag l*p.stock-A.tag i*q.stock) at bad
    exact noLt (tri bad (scale (positive m) dist.2)) csmall
  · intro bad
    change q.stock*p.stock ≤ (Int.ofNat m+1)*(A.tag i*q.stock-B.tag l*p.stock) at bad
    rw [timesComm q.stock p.stock] at bad
    exact noLt (tri bad (scale (positive m) dist.1)) csmall

theorem cauchy (ab : WindowSlope.le a b) (h : Uniform G a b) :
    RelationalTail.Cauchy (window G a b) := by
  intro k hk
  let N := delta b a
  let E := b.d*a.d
  have ep : 0<E := mulPos b.pos a.pos
  have hN : 0≤N := by
    change 0≤b.v*a.d-a.v*b.d
    change a.v*b.d≤b.v*a.d at ab
    omega
  let j := k*N+1
  have jp : 0<j := by
    have p := Int.mul_nonneg (weak hk) hN
    dsimp [j]
    omega
  obtain ⟨m,u⟩ := h j jp
  let n := m+m+1
  have en : Int.ofNat n+1=(Int.ofNat m+1)+(Int.ofNat m+1) := by
    dsimp [n]; omega
  refine ⟨n,?_⟩
  intro x y sx sy bad
  obtain ⟨np,hp,p,pa,pb,A,ah,rfl⟩ := sx
  obtain ⟨nq,hq,q,qa,qb,B,bh,rfl⟩ := sy
  have cmp {r : Nat} (v : n≤r) : Int.ofNat n+1≤Int.ofNat r+1 :=
    orderJoin (Int.ofNat_le.mpr v) (refl 1)
  have fixedA : (Int.ofNat n+1)*A.h<p.stock := by
    by_cases z : 0<A.h
    · exact weakStrict (rightScale z (cmp hp)) ah
    · exact weakStrict (Int.mul_nonpos_of_nonneg_of_nonpos (weak (positive n)) (order z)) p.stockPos
  have fixedB : (Int.ofNat n+1)*B.h<q.stock := by
    by_cases z : 0<B.h
    · exact weakStrict (rightScale z (cmp hq)) bh
    · exact weakStrict (Int.mul_nonpos_of_nonneg_of_nonpos (weak (positive n)) (order z)) q.stockPos
  have same : SameInterval p q :=
    ⟨same_trans pa qa.symm,same_trans pb qb.symm⟩
  have overlapBound : ∀ i, i<p.last → ∀ l, l<q.last →
      0 < mass (lift p q) (liftOther p q same) i l →
      j*(A.val i*B.S-B.val l*A.S) ≤ A.S*B.S := by
    intro i hi l hl ov
    have ⟨l1,l2⟩ := overlap_near same A B fixedA fixedB en hi hl ov
    exact u _ _ _ _ (tag_inside A pa pb hi) (tag_inside B qa qb hl)
      (A.valid i hi) (B.valid l hl) l1 l2
  have budget : k*N<E*j := by
    have p := rightScale jp (show 1≤E from ep)
    rw [Int.one_mul] at p
    exact Int.lt_of_lt_of_le (show k*N<j from refl _) p
  have w := scaled_error (mulPos p.stockPos q.stockPos) ep (mulPos A.pos B.pos)
    hk jp (WindowCauchy.width pa pb q) (one_sided same A B overlapBound) budget
  dsimp only [AdjacentSplice.read, RelationalTail.Sep] at bad
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at w bad
  exact noLt bad w

#print axioms one_sided
#print axioms scaled_error
#print axioms cauchy
end WindowOscillation
