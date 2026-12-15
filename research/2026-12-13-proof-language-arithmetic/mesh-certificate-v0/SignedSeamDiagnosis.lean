import FirstSeamReceipts
set_option autoImplicit false
namespace SignedSeamDiagnosis
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open CompletedPacket (increment)
open GlobalSeamJumps (Tree raw normalized prefixSum adjusted Certified)
open RawSeamCheck (check rejection)
open NamedGraph (Agree constant)
open OrdinaryTag (ordinary)
variable {a b x y d : Value}

def diagnose (p : Tree a b) : Option (Value × Value) :=
  (rejection p).map fun x => (x,prefixSum p x)

private theorem neutral (v : Value) : Same (add v (atom 0)) v := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [zeroTimes,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm v.d 1,Int.one_mul]

private theorem translate (h : Same x y) (F : RelationalTail.Family) :
    Agree F (constant x) → Agree F (constant y) := by
  intro k
  constructor
  · intro j hj
    obtain ⟨n,f⟩ := k.1 j hj
    refine ⟨n,?_⟩
    rintro v _ hv ⟨_,_,rfl⟩ z
    exact f v _ hv ⟨n,Nat.le_refl _,rfl⟩ (GaugeReplay.carrySep h.symm rfl z)
  · intro j hj
    obtain ⟨n,f⟩ := k.2 j hj
    refine ⟨n,?_⟩
    rintro _ v ⟨_,_,rfl⟩ hv z
    exact f _ v ⟨n,Nat.le_refl _,rfl⟩ hv (GaugeReplay.carrySep rfl h.symm z)

private theorem signed (h : ¬Same x (atom 0)) : lt (atom 0) x ∨ lt x (atom 0) := by
  by_cases p : 0*x.d < x.v*1
  · exact .inl p
  · by_cases q : x.v*1<0*x.d
    · exact .inr q
    · exact False.elim (h (anti (order p) (order q)))

theorem diagnosed (p : Tree a b) (h : diagnose p=some (x,d)) :
    rejection p=some x ∧ d=prefixSum p x ∧ lt a x ∧ lt x b ∧
      ¬Same d (atom 0) ∧ (lt (atom 0) d ∨ lt d (atom 0)) ∧
      ∀ u, le a u → lt u x → Same (increment (prefixSum p) u x) d := by
  unfold diagnose at h
  cases e : rejection p with
  | none => rw [e] at h; exact nomatch h
  | some y =>
    rw [e] at h
    cases h
    obtain ⟨ax,xb,ne,good⟩ := FirstBadSeam.first_prefix p e
    refine ⟨rfl,rfl,ax,xb,ne,signed ne,?_⟩
    intro u au ux
    exact same_trans (GaugeReplay.carryAdd rfl
      (same_trans (WindowPacket.neg_same (good u au ux))
        (show Same (neg (atom 0)) (atom 0) from rfl))) (neutral _)

/-- The same signed defect corrects every readout whose right endpoint is
    the first bad seam and whose left endpoint is earlier in the window. -/
theorem observed {p : Tree a b} {G : RationalDensity.Graph} (h : Certified p G)
    (e : diagnose p=some (x,d)) {u : Value} (au : le a u) (ux : lt u x) :
    Agree (ordinary G u x) (constant (add (increment (raw p) u x) d)) := by
  obtain ⟨_,_,_,xb,_,_,step⟩ := diagnosed p e
  exact translate (GaugeReplay.carryAdd rfl (step u au ux)) _
    ((GlobalSeamJumps.rational h).2 u x au ux (weak xb))

theorem executable (p : Tree a b) (h : check p=false) :
    ∃ x d, diagnose p=some (x,d) ∧ (lt (atom 0) d ∨ lt d (atom 0)) := by
  obtain ⟨x,e,_,_,_,_⟩ := FirstBadSeam.finds_earliest p h
  have q : diagnose p=some (x,prefixSum p x) := by unfold diagnose;rw [e];rfl
  exact ⟨x,_,q,(diagnosed p q).2.2.2.2.2.1⟩

private theorem constant_iff : Agree (constant x) (constant y) ↔ Same x y := by
  have sep {u v : Value} (h : lt u v) : RelationalTail.Sep (u.d*v.d) u v := by
    have q := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
    rw [timesComm _ 1,Int.one_mul] at q
    exact q
  constructor
  · intro s
    apply anti
    · apply order
      intro h
      obtain ⟨n,p⟩ := s.1 _ (mulPos y.pos x.pos)
      exact p x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ (sep h)
    · apply order
      intro h
      obtain ⟨n,p⟩ := s.2 _ (mulPos x.pos y.pos)
      exact p y x ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ (sep h)
  · intro s
    constructor
    · intro k hk
      refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ f
      exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep s.symm rfl f))
    · intro k hk
      refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ f
      exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep rfl s.symm f))

theorem unique_correction {p : Tree a b} {G : RationalDensity.Graph}
    (h : Certified p G) (e : diagnose p=some (x,d)) {u k : Value}
    (au : le a u) (ux : lt u x) :
    Agree (ordinary G u x) (constant (add (increment (raw p) u x) k)) ↔ Same k d := by
  constructor
  · intro r
    have q := observed h e au ux
    obtain ⟨_,_,_,xb,_,_,_⟩ := diagnosed p e
    have den := (OrdinaryTag.supply.mp (GlobalSeamJumps.rational h).1.1).2
    have sup := OrdinaryTag.supply.mpr ⟨ux,FreeReflection.interior den au ux (weak xb)
      (fun _ _ _ _ h=>h)⟩
    have eq := constant_iff.mp (NamedGraph.trans sup ⟨r.2,r.1⟩ q)
    have tr := GaugeReplay.carryAdd eq
      (show Same (neg (increment (raw p) u x)) (neg (increment (raw p) u x)) from rfl)
    have c := Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel
    exact same_trans (c _ _).symm (same_trans tr (c _ _))
  · intro r
    exact translate (GaugeReplay.carryAdd rfl r.symm) _ (observed h e au ux)

#print axioms unique_correction
#print axioms diagnosed
#print axioms observed
#print axioms executable
end SignedSeamDiagnosis
