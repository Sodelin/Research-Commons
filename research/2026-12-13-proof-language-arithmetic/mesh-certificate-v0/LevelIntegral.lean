import ReadingLevels
-- Adapted from CleanOscillation.cauchy. A common output graph is
-- no longer assumed: rows may use disjoint admissible ordinates.
set_option autoImplicit false
namespace LevelIntegral
open CoordinateStocks ModulusZone OverlayGeometry SignedOrderCore PairArithmetic
open AdjacentSplice WindowAddition ArbitraryTag RelationalTail

variable {G : Value → Value → Prop} {a b : Value} {p q : Native} {j : Int}

open WindowOscillation (InWindow one_sided scaled_error)
open ReadingLevels (Uniform)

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

private theorem average {a b c : Int} (p : a+a<c) (q : b+b<c) : a+b<c := by
  have t := weakStrict (orderJoin (weak p) (refl (b+b))) (show c+(b+b)<c+c by
    change c+(b+b)+1 ≤ c+c
    rw [asc]
    exact orderJoin (refl c) q)
  rw [shuffle a a b b] at t
  apply ltUnscale (positive 1)
  change (1+1:Int)*(a+b)<(1+1:Int)*c
  rw [distributeLeft,distributeLeft,Int.one_mul,Int.one_mul]
  exact t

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
  exact average l r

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
    have d1 := tri (orderJoin i2 (negOrder ca)) mi
    have d2 := tri (orderJoin (weak cb) (negOrder i1)) mi
    have d3 := tri (orderJoin j2 (negOrder cc)) mj
    have d4 := tri (orderJoin (weak cd) (negOrder j1)) mj
    have d5 := orderJoin d1 d4
    have d6 := orderJoin d3 d2
    have u {x y z : Int} : x + -y + (y + -z) = x-z := by
      rw [asc,←asc (-y),comm (-y) y,inverse,comm 0,Int.add_zero,←Int.sub_eq_add_neg]
    rw [u] at d5
    rw [u,comm (B.h*p.stock)] at d6
    exact ⟨d5,d6⟩
  have csmall := clipped eq A B ha hb
  constructor
  · intro bad
    change p.stock*q.stock ≤ (Int.ofNat m+1)*(B.tag l*p.stock-A.tag i*q.stock) at bad
    exact noLt (tri bad (scale (positive m) dist.2)) csmall
  · intro bad
    change q.stock*p.stock ≤ (Int.ofNat m+1)*(A.tag i*q.stock-B.tag l*p.stock) at bad
    rw [timesComm q.stock p.stock] at bad
    exact noLt (tri bad (scale (positive m) dist.1)) csmall

def diagonal (R : Nat → Value → Value → Prop) (a b : Value) : Family :=
  fun n => window (R n) a b n

theorem cauchy {R : Nat → Value → Value → Prop}
    (ab : WindowSlope.le a b) (h : Uniform R a b) :
    RelationalTail.Cauchy (diagonal R a b) := by
  intro k hk
  let N := delta b a
  let E := b.d*a.d
  have ep : 0<E := mulPos b.pos a.pos
  have hN : 0≤N := by
    change 0≤b.v*a.d-a.v*b.d
    change a.v*b.d≤b.v*a.d at ab
    have t := orderJoin ab (refl (-(a.v*b.d)))
    rw [inverse] at t
    exact t
  let j := k*N+1
  have jp : 0<j := by
    have p := scale hk hN
    rw [timesComm k 0,zeroTimes] at p
    change 0+1≤k*N+1
    exact orderJoin p (refl 1)
  obtain ⟨J,m,u⟩ := h j jp
  let n := m+m+1
  have en : Int.ofNat n+1=(Int.ofNat m+1)+(Int.ofNat m+1) := by
    have h : Int.ofNat (m+m)=Int.ofNat m+Int.ofNat m := Int.ofNat_add m m
    change (Int.ofNat (m+m)+1)+1=(Int.ofNat m+1)+(Int.ofNat m+1)
    rw [h,asc (Int.ofNat m+Int.ofNat m),shuffle]
  refine ⟨n+J,?_⟩
  intro x y sx sy bad
  obtain ⟨np,hp,p,pa,pb,A,ah,rfl⟩ := sx
  obtain ⟨nq,hq,q,qa,qb,B,bh,rfl⟩ := sy
  have Ip := Nat.le_trans (Nat.le_add_left _ _) hp
  have Iq := Nat.le_trans (Nat.le_add_left _ _) hq
  have hp := Nat.le_trans (Nat.le_add_right _ _) hp
  have hq := Nat.le_trans (Nat.le_add_right _ _) hq
  -- Reindex to the union only to reuse the finite comparison theorem.
  let V := fun x y => R np x y ∨ R nq x y
  let A' : Table (Sat V) p := ⟨A.S,A.pos,A.h,A.tag,A.val,A.inside,A.mesh,
    fun i hi => let ⟨x,y,t,l,r⟩ := A.valid i hi; ⟨x,y,.inl t,l,r⟩⟩
  let B' : Table (Sat V) q := ⟨B.S,B.pos,B.h,B.tag,B.val,B.inside,B.mesh,
    fun i hi => let ⟨x,y,t,l,r⟩ := B.valid i hi; ⟨x,y,.inr t,l,r⟩⟩
  have cmp {r : Nat} (v : n≤r) : Int.ofNat n+1≤Int.ofNat r+1 := by
    have h : Int.ofNat n+Int.ofNat (r-n)=Int.ofNat r := congrArg Int.ofNat (cut v)
    have t : Int.ofNat n≤Int.ofNat r := by
      change Int.NonNeg (Int.ofNat r-Int.ofNat n)
      rw [←h,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
      exact Int.NonNeg.mk _
    exact orderJoin t (refl 1)
  have fixedA : (Int.ofNat n+1)*A.h<p.stock := by
    by_cases z : 0<A.h
    · exact weakStrict (rightScale z (cmp hp)) ah
    · have z' := scale (positive n) (order z)
      rw [timesComm _ 0,zeroTimes] at z'
      exact weakStrict z' p.stockPos
  have fixedB : (Int.ofNat n+1)*B.h<q.stock := by
    by_cases z : 0<B.h
    · exact weakStrict (rightScale z (cmp hq)) bh
    · have z' := scale (positive n) (order z)
      rw [timesComm _ 0,zeroTimes] at z'
      exact weakStrict z' q.stockPos
  have same : SameInterval p q :=
    ⟨same_trans pa qa.symm,same_trans pb qb.symm⟩
  have overlapBound : ∀ i, i<p.last → ∀ l, l<q.last →
      0 < mass (lift p q) (liftOther p q same) i l →
      j*(A.val i*B.S-B.val l*A.S) ≤ A.S*B.S := by
    intro i hi l hl ov
    have ⟨l1,l2⟩ := overlap_near same A' B' fixedA fixedB en hi hl ov
    exact u np nq Ip Iq _ _ _ _ (tag_inside A pa pb hi) (tag_inside B qa qb hl)
      (A.valid i hi) (B.valid l hl) l1 l2
  have budget : k*N<E*j := by
    have p := rightScale jp (show 1≤E from ep)
    rw [Int.one_mul] at p
    change k*N+1≤E*j
    exact p
  have w := scaled_error (mulPos p.stockPos q.stockPos) ep (mulPos A.pos B.pos)
    hk jp (WindowCauchy.width pa pb q) (one_sided same A' B' overlapBound) budget
  dsimp only [A',B'] at w
  dsimp only [AdjacentSplice.read, RelationalTail.Sep] at bad
  have mix (x y z t : Int) : x*y*(z*t)=(y*t)*(x*z) := by
    rw [slide x y,switch y z,←slide x z,timesComm (x*z)]
  rw [switch B.S (CoordinateStocks.score p A.val),timesComm B.S q.stock,
    switch A.S (CoordinateStocks.score q B.val),timesComm A.S p.stock,mix] at w
  exact noLt bad w

theorem cut {F : Value → Family} (ab : WindowSlope.le a b) (bar : GaugeBar.Bar a b)
    (d : ReadingLevels.Valid F a b) (c : ReadingLevels.Local F a b) :
    CutShape.IsCut (ReadingLevels.rows F a b) :=
  CleanCut.cut (ReadingLevels.supply d ab) (cauchy ab (ReadingLevels.uniform ab bar d c))

#print axioms cut
#print axioms cauchy
end LevelIntegral
