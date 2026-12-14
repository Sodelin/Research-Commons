import RationalConverse
set_option autoImplicit false
namespace SecantAudit
open RelationalTail ModulusZone AdjacentSplice RationalAnchor SignedOrderCore PairArithmetic
open WindowAddition CoordinateStocks OverlayGeometry

def zero : Value := ⟨0,1,positive 0⟩
def tick (N : Nat) : Value := ⟨1,Int.ofNat (N+1),positive N⟩

-- These are abstract increment reports, not genuine tagged sums of zero.
-- Width h_N = 1/(N+1). At stage n return h_N when N≥n, zero otherwise.
def reports (N : Nat) : Family := fun n x => x = if n≤N then tick N else zero

private theorem tail {N : Nat} {x : Value} (h : Late (reports N) (N+1) x) : x=zero := by
  obtain ⟨i,u,v⟩ := h
  unfold reports at v
  rw [if_neg (Nat.not_le.mpr u)] at v
  exact v

theorem fixed (N : Nat) : At (reports N) zero := by
  apply strict
  · intro n
    have z : reports N (N+1+n) zero := by
      unfold reports
      rw [if_neg (Nat.not_le.mpr (Nat.le_add_right (N+1) n))]
    exact ⟨zero,⟨N+1+n,Nat.le_add_left _ _,z⟩,rfl⟩
  · intro k hk
    refine ⟨N+1,?_⟩
    intro x y a b bad
    rw [tail a,tail b] at bad
    exact noLt (refl _) (pos hk bad)

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

-- Even uniform absolute error does not control the quotient.
theorem uniform {N n : Nat} {x : Value} (h : reports N n x) :
    0≤x.v ∧ Int.ofNat (n+1)*x.v≤x.d := by
  unfold reports at h
  subst x
  by_cases c : n≤N
  · rw [if_pos c]
    change 0≤(1:Int) ∧ Int.ofNat (n+1)*1≤Int.ofNat (N+1)
    rw [timesComm,Int.one_mul]
    exact ⟨weak (positive 0),castLe (Nat.succ_le_succ c)⟩
  · rw [if_neg c]
    change 0≤(0:Int) ∧ Int.ofNat (n+1)*0≤1
    rw [Int.mul_zero]
    exact ⟨refl _,weak (positive 0)⟩

-- No single stage cutoff guarantees normalized error even ≤ 1/2
-- at all sufficiently short positive widths.
theorem diagonal : ¬(∃ m M : Nat, ∀ n N : Nat, m≤n → M≤N →
    ∀ x, reports N n x → 2*(x.v*(tick N).d) ≤ (tick N).v*x.d) := by
  rintro ⟨m,M,h⟩
  let r := m+M
  have e : reports r r (tick r) := by unfold reports;rw [if_pos (Nat.le_refl _)]
  have q := h r r (Nat.le_add_right _ _) (Nat.le_add_left _ _) _ e
  change 2*(1*(tick r).d)≤1*(tick r).d at q
  rw [Int.one_mul] at q
  have u := ltScale (tick r).pos (show (1:Int)<2 by decide)
  rw [timesComm _ 1,Int.one_mul,timesComm] at u
  exact noLt q u

private theorem mono (p : Native) {i j : Nat} (h : i≤j) (e : j≤p.last) :
    p.node i≤p.node j := by
  induction h with
  | refl => exact refl _
  | @step k _ ih => exact tri (ih (Nat.le_of_succ_le e)) (p.ordered k e)

private theorem endpoint {p : Native} {a b : Value}
    (l : Same (left p) a) (r : Same (right p) b) :
    (a.d*b.d)*p.node 0 = p.stock*(a.v*b.d) ∧
    (a.d*b.d)*p.node p.last = p.stock*(b.v*a.d) := by
  change p.node 0*a.d=a.v*p.stock at l
  change p.node p.last*b.d=b.v*p.stock at r
  constructor
  · rw [timesComm _ (p.node 0),←slide,l,timesComm a.v,slide]
  · rw [timesComm a.d,timesComm _ (p.node p.last),←slide,r,timesComm b.v,slide]

theorem ordered {G : Value → Value → Prop} {a b x : Value} {n : Nat}
    (h : window G a b n x) : a.v*b.d≤b.v*a.d := by
  obtain ⟨p,l,r,_⟩ := h
  have k := scale (mulPos a.pos b.pos) (mono p (Nat.zero_le p.last) (Nat.le_refl _))
  rw [(endpoint l r).1,(endpoint l r).2] at k
  exact unscale p.stockPos k

theorem degenerate {G : Value → Value → Prop} {a b x : Value} {n : Nat}
    (same : Same a b) (h : window G a b n x) : x.v=0 := by
  obtain ⟨p,l,r,T,_,rfl⟩ := h
  have k := endpoint l r
  have u : p.node p.last ≤ p.node 0 := by
    apply unscale (mulPos a.pos b.pos)
    unfold Same at same
    rw [k.1,k.2,same]
    exact refl _
  have z (i : Nat) (hi : i≤p.last) : p.node i=p.node 0 :=
    anti (tri (mono p hi (Nat.le_refl _)) u) (mono p (Nat.zero_le _) hi)
  have f (m : Nat) (e : m≤p.last) :
      roll (fun i => (p.node (i+1)-p.node i)*T.val i) m=0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [roll,ih (Nat.le_of_succ_le e),z (m+1) e,z m (Nat.le_of_succ_le e),diag,zeroTimes,Int.add_zero]
  exact f _ (Nat.le_refl _)

-- Exact signed secant remainder: with A=aD, B=bD and B≠A,
-- mean density minus f(a) is s(B-A)/(2D), not the slope s of f.
theorem remainder (s t D A B : Int) :
    AffineMidpoint.mass s t D A B =
      (B-A)*(2*(s*A+t*D)+s*(B-A)) := by
  have two (x : Int) : 2*x=x+x := by
    change ((1:Int)+1)*x=x+x
    rw [distributeLeft,Int.one_mul]
  have q (a b : Int) : a+a+(b-a)=a+b := by
    rw [asc,Int.sub_eq_add_neg,comm b,←asc a (-a),inverse,comm 0,Int.add_zero]
  rw [AffineMidpoint.mass,distribute 2,comm (2*(s*A)) (2*(t*D)),asc (2*(t*D)),two (s*A),
    timesSub,q,distribute s,comm (2*(t*D))]

#print axioms remainder
#print axioms fixed
#print axioms uniform
#print axioms diagonal
#print axioms ordered
#print axioms degenerate
end SecantAudit
