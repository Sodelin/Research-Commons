import CenteredGraph
import CleanGaugeUniform
set_option autoImplicit false
namespace LebesgueMargin
open ModulusZone (Value)
open RelationalTail (Family Supply Below Sep Lower Upper Cauchy mid)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open WindowOscillation (InWindow)
open CutAudit (lt Core)
open GaugeBar (Branch Left Right Bar)
open AdjacentSplice (Sat)
open ReverseLocal (atPoint)
variable {a b x y z p q : Value} {G : Value → Value → Prop} {P : Value → Family}
variable {E : Value → Value → Prop} {i j : Int}

-- No transitivity, symmetry, functional graph, or effective modulus assumed.
def Local (a b : Value) (E : Value → Value → Prop) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q, L p ∧ U q ∧ ∀ x y, InWindow x a b → InWindow y a b →
      lt p x → lt x q → lt p y → lt y q → E x y

def PairBound (a b : Value) (E : Value → Value → Prop) (k : Int) (x : Value) :=
  ∀ y, InWindow x a b → InWindow y a b → ¬Sep k x y → ¬Sep k y x → E x y

private theorem grow (p : 0<i) : j≤j+i := by
  have g := orderJoin (refl j) (weak p)
  rw [Int.add_zero] at g
  exact g

private theorem add_max (p : 0<i) (q : 0<j) : 0<i+j ∧ i≤i+j ∧ j≤i+j :=
  ⟨tri p (grow q),grow q,by rw [comm];exact grow p⟩

private theorem mono (p : 0<i) (h : i≤j) (e : Sep i x y) : Sep j x y :=
  tri e (rightScale ((gap _ _).mp (RelationalTail.pos p e)) h)

private theorem weaken (p : 0<i) (h : i≤j) (e : PairBound a b E i x) :
    PairBound a b E j x :=
  fun y ax ay u v => e y ax ay (fun t => u (mono p h t)) (fun t => v (mono p h t))

private theorem start (h : lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

private theorem tr (p : le x y) (q : le y z) : le x z := by
  have f := scale z.pos p
  have g := scale x.pos q
  apply unscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem tl (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem halves (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

variable {l r : Nat → Value}

private theorem bounds (h : Branch a b l r) (ab : le a b) (i : Nat) :
    le (l i) (r i) := by
  induction i with
  | zero => rw [h.1,h.2.1];exact ab
  | succ i ih =>
    rcases h.2.2 i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
    · exact (halves ih).1
    exact (halves ih).2

private theorem nested (h : Branch a b l r) (ab : le a b) {i j : Nat} (ij : i≤j) :
    le (l i) (l j) ∧ le (r j) (r i) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero ij];exact ⟨refl _,refl _⟩
  | succ j ih =>
    cases Nat.eq_or_lt_of_le ij with
    | inl e => rw [e];exact ⟨refl _,refl _⟩
    | inr t =>
      obtain ⟨u,v⟩ := ih (Nat.le_of_lt_succ t)
      obtain ⟨g,f⟩ := halves (bounds h ab j)
      rcases h.2.2 j with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
      · exact ⟨u,tr f v⟩
      exact ⟨tr u g,v⟩


-- A single radius on any compact rational interval. Close pairs can
-- cross the midpoint at any level; only the first point is restricted
-- to a given bisection cell.
theorem number (ab : le a b) (bar : Bar a b) (h : Local a b E) :
    ∃ k : Int, 0<k ∧ ∀ x, PairBound a b E k x := by
  let Q (u v : Value) := ∃ k : Int, 0<k ∧
    ∀ x, le u x → le x v → PairBound a b E k x
  have fac : Q a b := by
    apply bar Q
    · rintro u v ⟨k,d,f⟩ ⟨j,p,g⟩
      obtain ⟨s,i,o⟩ := add_max d p
      refine ⟨_,s,?_⟩
      intro x ux xv
      by_cases t : x.v*(mid u v).d<(mid u v).v*x.d
      · exact weaken d i (f _ ux (weak t))
      exact weaken p o (g _ (order t) xv)
    intro l r bisection
    obtain ⟨p,q,⟨i,lp⟩,⟨j,uq⟩,e⟩ := h _ _ (GaugeBar.cut bisection ab)
      (fun x t => ⟨0,by rw [bisection.1];exact t⟩)
      (fun x t => ⟨0,by rw [bisection.2.1];exact t⟩)
    let N := i+j
    have pl := tt lp (nested bisection ab (Nat.le_add_right i j)).1
    have rq := tl (nested bisection ab (Nat.le_add_left j i)).2 uq
    obtain ⟨k,f,g⟩ := add_max (mulPos p.pos (l N).pos) (mulPos (r N).pos q.pos)
    refine ⟨N,_,k,?_⟩
    intro x lx xr y ax ay xy yx
    have px := tt pl lx
    have xq := tl xr rq
    apply e x y ax ay px xq
    · by_cases d : p.v*y.d<y.v*p.d
      · exact d
      exact False.elim (yx (mono (mulPos p.pos (l N).pos) f
        (CutMesh.left (mulPos p.pos (l N).pos) (order d) (CutMesh.right (mulPos p.pos (l N).pos) lx (start pl)))))
    by_cases d : y.v*q.d<q.v*y.d
    · exact d
    exact False.elim (xy (mono (mulPos (r N).pos q.pos) g
      (CutMesh.right (mulPos (r N).pos q.pos) (order d) (CutMesh.left (mulPos (r N).pos q.pos) xr (start rq)))))
  obtain ⟨k,hk,g⟩ := fac
  exact ⟨k,hk,fun x y ax => g _ ax.1 ax.2 y ax⟩

def Narrow (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ L U, Core L U →
    (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q l u, L p ∧ U q ∧ ¬Sep j l u ∧ CenteredGraph.Band G a b p q l u

theorem uniform (ab : le a b) (bar : Bar a b) (h : Narrow G a b) :
    WindowOscillation.Uniform G a b := by
  intro j hj
  let E (x y : Value) := ∀ u v, Sat G x u → Sat G y v → ¬Sep j v u
  have e : Local a b E := by
    intro L U c lo hi
    obtain ⟨p,q,l,w,lp,uq,narrow,g⟩ := h j hj L U c lo hi
    refine ⟨p,q,lp,uq,?_⟩
    intro x y ax ay px xq py yq u v hu hv bad
    have uw := (g _ _ ax.1 ax.2 px xq hu).2
    have lv := (g _ _ ay.1 ay.2 py yq hv).1
    exact narrow (CutMesh.left hj lv (CutMesh.right hj uw bad))
  obtain ⟨k,p,f⟩ := number ab bar e
  obtain ⟨m,z⟩ := oneRep p
  rw [z] at f
  refine ⟨m,?_⟩
  intro x y u v ax ay hu hv l r
  have n := f _ _ ax ay l r _ _ hu hv
  rw [timesComm u.d v.d]
  exact order (fun bad => n (weak bad))

theorem pointwise (h : CenteredGraph.Pointwise P G a b) : Narrow G a b := by
  intro j hj L U c lo hi
  obtain ⟨V,W,d,⟨v,f⟩,⟨w,g⟩,t,_,_⟩ := h L U c lo hi
  obtain ⟨l,u,i,o,k⟩ := CutMesh.narrow d f g hj
  obtain ⟨p,q,lp,uq,e⟩ := t _ _ i o
  exact ⟨p,q,l,u,lp,uq,k,e⟩

theorem from_bands (h : SecantBand.Common P G a b) : Narrow G a b := by
  intro j hj L U c lo hi
  obtain ⟨p,q,l,u,lp,uq,k,e,_⟩ := h j hj L U c lo hi
  exact ⟨p,q,l,u,lp,uq,k,e⟩

theorem ordinary (ab : lt a b) (dense : DenseGauge.Dense G a b)
    (h : CenteredGraph.Pointwise P G a b) (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → Bar x y)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) :
    GaugeOrdinary.Conclusion P G a b := by
  have bar := bars a b (refl _) (refl _) ab
  have common := CenteredGraph.common ab dense h s bars
  have g := SecantBand.strict common
  have weakab : le a b := weak ab
  have adapted := DenseGauge.adapted weakab g dense
    (fun _ hj n => GaugeCompact.locate weakab
      (GaugeBar.finite weakab (DenseGauge.charts ab dense g hj n) bar))
  exact CleanGaugeUniform.adapted weakab adapted s cl cr (uniform weakab bar (pointwise h))

#print axioms number
#print axioms uniform
#print axioms pointwise
#print axioms from_bands
#print axioms ordinary
end LebesgueMargin
