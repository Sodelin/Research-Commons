import CircleNorm
set_option autoImplicit false
namespace CircleCover
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open CircleCompletion (Weak Up Down)
open MovingWindow (atom)
open OrientedCut (neg involution)
open CutAudit (lt)
open WindowSlope (le)
variable {A B : Point} {x y z : Value} {k n : Int}

private theorem reverse_lt (h : lt x y) : lt (neg y) (neg x) := by
  dsimp only [lt,OrientedCut.neg]
  rw [timesComm (-y.v),timesComm (-x.v),timesNeg,timesNeg,timesComm x.d,timesComm y.d]
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact (gap _ _).mp h

def reflect (A : Point) : Point where
  L t := A.U (neg t)
  U t := A.L (neg t)
  core := by
    constructor
    · exact fun t u l => A.core.apart _ l u
    · exact fun t u h => (A.core.locate _ _ (reverse_lt h)).symm
    · intro t u
      obtain ⟨z,h,e⟩ := A.core.right _ u
      have a := reverse_lt h
      rw [involution] at a
      exact ⟨neg z,a,by rw [involution]; exact e⟩
    intro t l
    obtain ⟨z,h,e⟩ := A.core.left _ l
    have a := reverse_lt h
    rw [involution] at a
    exact ⟨neg z,a,by rw [involution]; exact e⟩
  left := by
    obtain ⟨x,h⟩ := A.right
    exact ⟨neg x,by rw [involution];exact h⟩
  right := by
    obtain ⟨x,h⟩ := A.left
    exact ⟨neg x,by rw [involution];exact h⟩

theorem reflect_left (A : Point) (x : Value) : (reflect A).L (neg x) ↔ A.U x := by
  change A.U (neg (neg x)) ↔ _
  rw [involution]

theorem reflect_right (A : Point) (x : Value) : (reflect A).U (neg x) ↔ A.L x := by
  change A.L (neg (neg x)) ↔ _
  rw [involution]

def Observe (k : Int) (A : Point) (x : Value) := Up k A x ∧ Down k A x

theorem reverse_observation (e : Observe k A x) : Observe k (reflect A) (neg x) := by
  obtain ⟨⟨u,s,h⟩,l,f,g⟩ := e
  exact ⟨⟨neg l,(reflect_right _ _).mpr f,mt OrientedCut.reflected.mp g⟩,
    neg u,(reflect_left _ _).mpr s,mt OrientedCut.reflected.mp h⟩

theorem recover (e : Observe k (reflect A) x) : Observe k A (neg x) := by
  obtain ⟨⟨u,s,h⟩,l,f,g⟩ := e
  exact ⟨⟨neg l,f,mt OrientedCut.reflected.mp g⟩,neg u,s,mt OrientedCut.reflected.mp h⟩

theorem certify (h : Down 8 A x) (e : Sep 8 y x) : A.L y := by
  obtain ⟨l,f,g⟩ := h
  apply CutAudit.down A.core _ f
  exact order (fun q => g (CutMesh.left (positive 7) (weak q) e))

theorem robust (h : A.L y) (f : Sep 8 x y) (e : 8≤n) (s : Up n A z) : lt x z := by
  obtain ⟨u,t,g⟩ := s
  by_cases q : x.v*z.d<z.v*x.d
  · exact q
  have d := CutMesh.right (positive 7) (weak (CutAudit.separated A.core h t))
    (CutMesh.left (positive 7) (order q) f)
  exact False.elim (g (tri d (rightScale ((gap _ _).mp (RelationalTail.pos (positive 7) d)) e)))

def eighths (m : Int) : Value := ⟨m,8,positive 7⟩

def Orient (b : Bool) (A : Point) : Point := if b then A else reflect A

def choose (x : Value) : Bool := decide (0≤x.v)

theorem two (e : Observe 8 A x) :
    (Orient (choose x) A).L (eighths (-1)) := by
  by_cases h : 0≤x.v
  · unfold Orient choose
    rw [if_pos (decide_eq_true h)]
    have f : le (atom 0) x := by
      change 0*x.d≤x.v*1
      rw [zeroTimes,timesComm,Int.one_mul]
      exact h
    exact certify e.2 (CutMesh.right (positive 7) f
      (show Sep 8 (eighths (-1)) (atom 0) by unfold RelationalTail.Sep;decide))
  unfold Orient choose
  rw [if_neg (fun p => h (of_decide_eq_true p))]
  have f : le (atom 0) (neg x) := by
    have d := negOrder (order (fun p => h (weak p)))
    rw [Int.neg_zero] at d
    change 0*x.d≤ -x.v*1
    rw [zeroTimes,timesComm,Int.one_mul]
    exact d
  exact certify (reverse_observation e).2 (CutMesh.right (positive 7) f
    (show Sep 8 (eighths (-1)) (atom 0) by unfold RelationalTail.Sep;decide))

#print axioms reflect
#print axioms reverse_observation
#print axioms recover
#print axioms certify
#print axioms robust
#print axioms two

theorem denominator {m : Int} (h : lt (eighths m) x) : (8+m)*x.d < 8*(x.d+x.v) := by
  apply (gap _ _).mpr
  rw [distributeLeft,distribute,Int.sub_eq_add_neg,flipSum,shuffle,PairArithmetic.inverse,
    comm 0,Int.add_zero,timesComm 8 x.v]
  exact (gap _ _).mp h

theorem two_margin (e : Observe 8 A x) (r : 8≤n) (f : Observe n (Orient (choose x) A) y) :
    6*y.d < 8*(y.d+y.v) :=
  denominator (robust (two e)
    (show Sep 8 (eighths (-2)) (eighths (-1)) by unfold RelationalTail.Sep;decide) r f.1)

theorem two_total (A : Point) :
    ∃ b, (Orient b A).L (eighths (-1)) ∧ ∀ n, 8≤n → ∀ y, Observe n (Orient b A) y →
      6*y.d < 8*(y.d+y.v) := by
  obtain ⟨v,a,b,r,s,h,t,g⟩ := ClosureTag.exists_estimate A (show (0:Int)<8 from positive 7)
  have e : Observe 8 A v := ⟨⟨b,s,fun q => h (CutMesh.left (positive 7) t q)⟩,
    a,r,fun q => h (CutMesh.right (positive 7) g q)⟩
  exact ⟨choose v,two e,fun _ f _ p => two_margin e f p⟩

#print axioms denominator
#print axioms two_margin
#print axioms two_total
end CircleCover
