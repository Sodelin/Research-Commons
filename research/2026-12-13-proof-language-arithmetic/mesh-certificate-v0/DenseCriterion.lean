import DenseGauge
set_option autoImplicit false
namespace DenseGauge
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic GaugeSupremum
open WindowSlope (le)
open AdjacentSplice (Same Sat)
open WindowAddition (window at_cutoff)
open CutMesh (left right)
variable {P : Value → Family} {G : Value → Value → Prop} {a b x y : Value}

private theorem eqle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h];exact refl _

private theorem cross (f : Nat → Value) (N : Nat) (h : le (f 0) x)
    (u : CutAudit.lt x (f N)) :
    ∃ i, i<N ∧ le (f i) x ∧ le x (f (i+1)) := by
  induction N with
  | zero => exact False.elim (noLt h u)
  | succ n ih =>
    by_cases q : x.v*(f n).d<(f n).v*x.d
    · obtain ⟨i,g,l,r⟩ := ih q
      exact ⟨i,Nat.lt_succ_of_lt g,l,r⟩
    exact ⟨n,Nat.lt_succ_self _,order q,weak u⟩

-- A fine table has a supported tag in every sufficiently wide open subinterval.
theorem interior (s : Supply (window G a b)) (ax : le a x) (yb : le y b) (xy : CutAudit.lt x y) :
    ∃ t, CutAudit.lt x t ∧ CutAudit.lt t y ∧ ∃ z, Sat G t z := by
  have u := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp xy)
  rw [timesComm _ 1,Int.one_mul] at u
  obtain ⟨l,r⟩ := halve (x:=x) (y:=y) (k:=x.d*y.d) u
  have k : 0<2*(x.d*y.d) := mulPos (positive 1) (mulPos x.pos y.pos)
  obtain ⟨n,e⟩ := oneRep k
  obtain ⟨_,z⟩ := s n
  obtain ⟨p,pa,pb,A,fine,_⟩ := at_cutoff z
  let V := fun i => (⟨p.node i,p.stock,p.stockPos⟩ : Value)
  have a0 : le (V 0) (mid x y) := weak (RelationalTail.pos k (left k (eqle pa) (left k ax l)))
  have b0 : CutAudit.lt (mid x y) (V p.last) :=
    RelationalTail.pos k (right k (eqle (show Same b (V p.last) from pb.symm)) (right k yb r))
  obtain ⟨i,t,il,ir⟩ := cross V p.last a0 b0
  have small : ¬Sep (2*(x.d*y.d)) (V i) (V (i+1)) := by
    intro bad
    rw [e] at bad
    change p.stock*p.stock≤Int.ofNat (n+1)*(p.node (i+1)*p.stock-p.node i*p.stock) at bad
    rw [←subTimes,←slide,timesComm (_*_)] at bad
    exact noLt (tri (unscale p.stockPos bad) (scale (positive n) (A.mesh i t))) fine
  let w : Value := ⟨A.tag i,p.stock,p.stockPos⟩
  have li : le (V i) w := rightScale p.stockPos (A.inside i t).1
  have ri : le w (V (i+1)) := rightScale p.stockPos (A.inside i t).2
  have tr {x y z : Value} (h : le x y) (g : le y z) : le x z := by
    have f := scale z.pos h
    have q := scale x.pos g
    apply unscale y.pos
    simp only [slide,switch,timesComm] at f q ⊢
    exact tri f q
  refine ⟨w,?_,?_,_,A.valid i t⟩
  · by_cases v : x.v*w.d<w.v*x.d
    · exact v
    exact False.elim (small (right k ir (left k (tr li (order v)) l)))
  · by_cases v : w.v*y.d<y.v*w.d
    · exact v
    exact False.elim (small (left k il (right k (tr (order v) ri) r)))

theorem of_supply (s : Supply (window G a b)) : Dense G a b := by
  intro x y ax yb xy
  obtain ⟨t,l,r,w⟩ := interior s ax yb xy
  exact ⟨t,weak l,weak r,w⟩

theorem criterion (ab : le a b) (h : StrictGauge.Strict P G a b)
    (loc : ∀ j : Int, ∀ hj : 0<j, ∀ n, Locate a b (radius P G a b hj) n) :
    GaugeWindow.Adapted P G a b ↔ Dense G a b := by
  refine ⟨?_,fun d => adapted ab h d loc⟩
  intro r
  obtain ⟨_,c,_⟩ := r 1 (positive 0)
  apply of_supply
  intro n
  obtain ⟨p,pa,pb,A,fine,_⟩ := c n
  exact ⟨_,n,Nat.le_refl _,p,pa,pb,A,fine,rfl⟩

#print axioms criterion
#print axioms interior
#print axioms of_supply
end DenseGauge
