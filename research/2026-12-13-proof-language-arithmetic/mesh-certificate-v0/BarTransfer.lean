import LebesgueMargin
set_option autoImplicit false
namespace BarTransfer
open ModulusZone (Value)
open RelationalTail (Sep mid Family Cauchy)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open GaugeBar (Branch Bar)
variable {a b x y z u v l r p q w t : Value}

private theorem tr (p : le x y) (q : le y z) : le x z := by
  have f := scale z.pos p
  have g := scale x.pos q
  apply unscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem middle (h : lt x y) : lt x (mid x y) ∧ lt (mid x y) y := by
  have d : 1≤y.v*x.d-x.v*y.d := (gap _ _).mp h
  have c : Sep (x.d*y.d) x y := by
    have j := scale (mulPos x.pos y.pos) d
    rw [timesComm _ 1,Int.one_mul] at j
    exact j
  have s := RelationalTail.halve c
  have k := mulPos (positive 1) (mulPos x.pos y.pos)
  exact ⟨RelationalTail.pos k s.1,RelationalTail.pos k s.2⟩


-- One finite left/right address in two bisection trees. No inverse
-- of the rational representation or canonical reduction is needed.
inductive Trace : Value → Value → Value → Value → Value → Value → Value → Value → Prop
  | stop {a b x y : Value} : Trace a b x y a b x y
  | lo {a b x y l r p q : Value} : Trace a (mid a b) x (mid x y) l r p q → Trace a b x y l r p q
  | hi {a b x y l r p q : Value} : Trace (mid a b) b (mid x y) y l r p q → Trace a b x y l r p q

private theorem inside (e : Trace a b x y l r p q) (ab : lt a b) :
    le a l ∧ le r b ∧ lt l r := by
  induction e with
  | stop => exact ⟨refl _,refl _,ab⟩
  | lo _ ih =>
    obtain ⟨m,n⟩ := middle ab
    obtain ⟨u,v,w⟩ := ih m
    exact ⟨u,tr v (weak n),w⟩
  | hi _ ih =>
    obtain ⟨m,n⟩ := middle ab
    obtain ⟨u,v,w⟩ := ih n
    exact ⟨tr (weak m) u,v,w⟩

private theorem extend (e : Trace a b x y l r p q) :
    Trace a b x y l (mid l r) p (mid p q) ∧
    Trace a b x y (mid l r) r (mid p q) q := by
  induction e with
  | stop => exact ⟨.lo .stop,.hi .stop⟩
  | lo _ ih => exact ⟨.lo ih.1,.lo ih.2⟩
  | hi _ ih => exact ⟨.hi ih.1,.hi ih.2⟩

theorem unique (ab : lt a b) (e : Trace a b x y l r p q) (h : Trace a b x y l r w t) :
    p=w ∧ q=t := by
  induction e generalizing w t with
  | stop =>
    obtain ⟨m,n⟩ := middle ab
    cases h with
    | stop => exact ⟨rfl,rfl⟩
    | lo z => exact False.elim (noLt (inside z m).2.1 n)
    | hi z => exact False.elim (noLt (inside z n).1 m)
  | lo z ih =>
    obtain ⟨m,n⟩ := middle ab
    cases h with
    | stop => exact False.elim (noLt (inside z m).2.1 n)
    | lo e' => exact ih m e'
    | hi e' => exact False.elim (noLt (tr (inside z m).2.1 (inside e' n).1) (inside z m).2.2)
  | hi z ih =>
    obtain ⟨m,n⟩ := middle ab
    cases h with
    | stop => exact False.elim (noLt (inside z n).1 m)
    | lo e' => exact False.elim (noLt (tr (inside e' m).2.1 (inside z n).1) (inside z n).2.2)
    | hi e' => exact ih n e'

def follow (l : Nat → Value) (x y : Value) : Nat → Value × Value
  | 0 => (x,y)
  | i+1 =>
    let s := follow l x y i
    if (l i).v*(l (i+1)).d < (l (i+1)).v*(l i).d then (mid s.1 s.2,s.2)
    else (s.1,mid s.1 s.2)

theorem transfer (ab : lt a b) (bar : Bar a b) (x y : Value) : Bar x y := by
  intro Q close hit
  let R (l r : Value) := ∀ p q, Trace a b x y l r p q → Q p q
  suffices h : R a b from h x y .stop
  apply bar R
  · intro l r f g p q e
    exact close p q (f _ _ (extend e).1) (g _ _ (extend e).2)
  intro l r branch
  let F := follow l x y
  have track : Branch x y (fun i => (F i).1) (fun i => (F i).2) := by
    refine ⟨rfl,rfl,?_⟩
    intro i
    dsimp only [F,follow]
    split
    · exact .inr ⟨rfl,rfl⟩
    exact .inl ⟨rfl,rfl⟩
  have trace (i : Nat) : Trace a b x y (l i) (r i) (F i).1 (F i).2 := by
    induction i with
    | zero => rw [branch.1,branch.2.1];exact .stop
    | succ i ih =>
      have t := (inside ih ab).2.2
      dsimp only [F,follow]
      rcases branch.2.2 i with ⟨m,n⟩|⟨m,n⟩
      · rw [m,n,if_neg (noLt (refl _))]
        exact (extend ih).1
      have mt := (middle t).1
      unfold lt at mt
      rw [m,n,if_pos mt]
      exact (extend ih).2
  obtain ⟨i,f⟩ := hit _ _ track
  refine ⟨i,?_⟩
  intro p q e
  obtain ⟨u,v⟩ := unique ab e (trace i)
  rw [u,v]
  exact f

theorem equivalent (ab : lt a b) (xy : lt x y) : Bar a b ↔ Bar x y :=
  ⟨fun h => transfer ab h x y,fun h => transfer xy h a b⟩

theorem ordinary {P : Value → Family} {G : Value → Value → Prop}
    (ab : lt a b) (dense : DenseGauge.Dense G a b)
    (h : CenteredGraph.Pointwise P G a b) (s : EndpointTest.Supplied P a b)
    (bar : Bar a b)
    (cl : Cauchy (ReverseLocal.atPoint P a)) (cr : Cauchy (ReverseLocal.atPoint P b)) :
    GaugeOrdinary.Conclusion P G a b :=
  LebesgueMargin.ordinary ab dense h s (fun i j _ _ _ => transfer ab bar i j) cl cr

#print axioms unique
#print axioms transfer
#print axioms equivalent
#print axioms ordinary
end BarTransfer
