import CircleQuarterChange
set_option autoImplicit false
namespace CircleTransition
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open CircleCover (Axis front lateral forward cross reflect lookup)
open CircleSigned (Snap Readout inverseScale)
open OrientedCut (neg involution)
open CircleChart (point X Y stock_pos sq)
open SimplePole (mag)
open AdjacentSplice (Same)
variable {i j : Axis} {A B T U : Point} {x y t u : Value} {k : Int}


open WindowSlope (le)
open MovingWindow (atom)

private theorem separate {x y : Value} (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have t := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at t
  exact t

theorem magnitude (v : CircleSigned.Valid t) : mag t≤2*(t.d*t.d) := by
  have s := (CircleCartesian.valid_iff.mp (CircleSigned.projection_valid v).1).1
  change 0≤t.d*t.d-t.v*t.v at s
  have w := orderJoin s (refl (t.v*t.v))
  rw [comm 0,Int.add_zero,Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at w
  rw [mag,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  exact orderJoin w (refl _)

theorem negative (v : CircleSigned.Valid t) (h : t.v≤0) : le (point t).2 t := by
  have g := negOrder h
  rw [Int.neg_zero] at g
  have m := negOrder (CircleChart.scale0 g (magnitude v))
  rw [timesComm (-t.v),timesNeg,Int.neg_neg,timesComm (-t.v),timesNeg,Int.neg_neg] at m
  change 2*(t.d*t.v)*t.d≤t.v*mag t
  simp only [slide,switch,timesComm] at m ⊢
  exact m

theorem lateral_eq (A B : Point) (i : Axis) : front A B (next i) = lateral A B i := by
  cases i <;> rfl

theorem source_domain (c : At A B i T) (d : At A B (next i) U) :
    CircleCompletion.Domain T := by
  have f := (CircleSigned.intrinsic.mp (CircleSigned.coverage.mpr ⟨U,CircleSigned.readout.mp d⟩)).1
  rw [lateral_eq] at f
  have e : ¬T.U (atom 0) := by
    intro h
    obtain ⟨x,r,w⟩ := T.core.right _ h
    have k := mulPos x.pos (atom 0).pos
    have b := mulPos (positive 1) k
    obtain ⟨t,j⟩ := CircleSigned.sample c.1 (mulPos (positive 1) (mulPos (positive 7) b))
    obtain ⟨v,_,s⟩ := c.2 _ b t j
    have z := rightScale b (show (1:Int)≤2*8 by decide)
    rw [Int.one_mul,slide] at z
    obtain ⟨l,q,p⟩ := (CircleSigned.trim b z j).2.2.2
    have g := (RelationalTail.split (separate r) t).resolve_left
      (fun g => p (CutMesh.left b (weak (CutAudit.separated T.core q w)) g))
    have a := RelationalTail.pos b g
    change t.v*1 < 0*t.d at a
    rw [timesComm,Int.one_mul,zeroTimes] at a
    obtain ⟨y,u,m⟩ := s.2.2.1
    exact m (CutMesh.left b (negative v (weak a)) (CutMesh.right b (weak (f.1.2 _ u)) g))
  refine ⟨⟨fun p a => (T.core.locate p _ a).resolve_right e,?_⟩,c.1.2⟩
  intro p a
  by_cases z : (atom 0).v*p.d<p.v*(atom 0).d
  · exact z
  exact False.elim (e (CutAudit.up T.core (order z) a))

def clipped (t : Value) := step (CircleSigned.front t) (CircleSigned.front_pos t)

theorem closed_transition (hk : 0<k) (c : At A B i T) (d : At A B (next i) U)
    (s : Snap (need k) T t) : Snap k U (clipped t) :=
  shifted hk c d (CircleSigned.nonnegative (CircleSigned.clamp_front (need_pos hk)
    (source_domain c d) s)) _


theorem target_front (c : At A B i T) (a : CircleCompletion.Domain T) :
    CircleCompletion.Domain (front A B (next i)) := by
  rw [lateral_eq]
  apply CircleCartesian.admissible
  intro k hk
  obtain ⟨t,h⟩ := CircleCompletion.sample a (mulPos (positive 1) (mulPos (positive 7) hk))
  obtain ⟨_,_,s⟩ := c.2 _ hk t (CircleSigned.nonnegative h)
  have j := (CircleCartesian.valid_iff.mp (show CircleCompletion.Valid t from ⟨h.1,h.2.1⟩)).1
  refine ⟨(point t).2,?_,s.2⟩
  change 0*mag t ≤ Y t*1
  rw [zeroTimes,timesComm,Int.one_mul]
  exact CircleChart.nonneg (weak (positive 1)) (CircleChart.nonneg (weak t.pos) j)

def Law (T U : Point) :=
  ∀ k : Int, 0<k → ∀ t, Snap (need k) T t → Snap k U (clipped t)

private theorem law_not_less (a : CircleSigned.Domain T) (p : Law T U) (q : Law T A) :
    ¬CutHost.less U A := by
  rintro ⟨x,e,f⟩
  obtain ⟨y,l,w⟩ := A.core.left x f
  have h := mulPos x.pos y.pos
  have b := mulPos (positive 1) h
  obtain ⟨t,s⟩ := CircleSigned.sample a (need_pos b)
  obtain ⟨r,u,v⟩ := (p _ b t s).2.2.2
  obtain ⟨z,c,d⟩ := (q _ b t s).2.2.1
  have g := CutMesh.left h (weak (CutAudit.separated U.core u e))
    (CutMesh.right h (weak (CutAudit.separated A.core w c)) (separate l))
  exact (RelationalTail.split g (clipped t)).elim v d

theorem law_unique (a : CircleSigned.Domain T) (p : Law T U) (q : Law T A) :
    CutHost.Same U A := CutHost.tight (law_not_less a p q) (law_not_less a q p)

theorem target_norm (c : At A B i T) :
    CircleSigned.Norm (front A B (next i)) (lateral A B (next i)) := by
  have r := CircleCover.norm_shift (CircleSigned.norm_limit
    (CircleSigned.coverage.mpr ⟨T,CircleSigned.readout.mp c⟩))
  rw [lateral_eq]
  intro k hk
  obtain ⟨n,p,f⟩ := r k hk
  refine ⟨n,p,?_⟩
  intro x y u v
  apply f _ _ u
  cases i
  · exact v
  · exact v
  · have g := CircleCover.push (CircleCover.push v)
    rw [involution] at g
    exact g
  have g := CircleCover.push (CircleCover.push v)
  rw [involution] at g
  exact g

theorem target_domain (c : At A B i T) :
    CircleSigned.Domain (lateral A B (next i)) := by
  apply CircleSigned.admissible
  intro k hk
  obtain ⟨t,s⟩ := CircleSigned.sample c.1 (mulPos (positive 1) (mulPos (positive 7) hk))
  obtain ⟨p,q⟩ := global_snap hk c s
  exact ⟨_,(CircleCover.spin (next i) p q).2⟩

theorem overlap (c : At A B i T) :
    CircleCompletion.Domain T ↔
    ∃ U, At A B (next i) U ∧ Law T U ∧ ∀ V, Law T V → CutHost.Same U V := by
  constructor
  · intro q
    obtain ⟨U,d,_⟩ := CircleSigned.full_range.mp
      ⟨target_front c q,target_domain c,target_norm c⟩
    have e : Law T U := fun _ hk _ s => closed_transition hk c d s
    exact ⟨_,d,e,fun _ => law_unique c.1 e⟩
  rintro ⟨_,d,_⟩
  exact source_domain c d

#print axioms target_norm
#print axioms target_domain
#print axioms target_front
#print axioms law_unique
#print axioms overlap
#print axioms magnitude
#print axioms negative
#print axioms lateral_eq
#print axioms source_domain
#print axioms clipped
#print axioms closed_transition
end CircleTransition
