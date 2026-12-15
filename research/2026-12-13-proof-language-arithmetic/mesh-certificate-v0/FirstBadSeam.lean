import RawSeamCheck
set_option autoImplicit false
namespace FirstBadSeam
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open MovingWindow (atom)
open CompletedPacket (increment)
open GlobalSeamJumps (Tree raw normalized prefixSum positive_span)
open RawSeamCheck (sameBit sameBit_iff sites findBad rejection check)
variable {a b x y : Value}

private def Ordered : List Value → Prop
  | [] => True
  | x::xs => (∀ y, y∈xs → lt x y) ∧ Ordered xs

private theorem mem_split {t : Value} (u v : List Value) (h : t∈u++v) :
    t∈u ∨ t∈v := by
  induction u with
  | nil => exact .inr h
  | cons _ _ ih =>
    cases h with
    | head _ => exact .inl (.head _)
    | tail _ h => exact (ih h).imp_left (List.Mem.tail _)

private theorem ordered_append {u v : List Value} (p : Ordered u) (q : Ordered v)
    (cross : ∀ x y, x∈u → y∈v → lt x y) : Ordered (u++v) := by
  induction u with
  | nil => exact q
  | cons x xs ih =>
    refine ⟨?_,ih p.2 (fun z y f g=>cross z y (.tail _ f) g)⟩
    intro y h
    cases mem_split xs v h with
    | inl h => exact p.1 y h
    | inr h => exact cross x y (.head _) h

private theorem sorted (p : Tree a b) : Ordered (sites p) := by
  induction p with
  | leaf _ _ => exact True.intro
  | @join a m b L R l r =>
    apply ordered_append l (show Ordered (m::sites R) from ⟨fun _ h=>(RawSeamCheck.bounds R h).1,r⟩)
    intro x y xm h
    have q := (RawSeamCheck.bounds L xm).2
    cases h with
    | head _ => exact q
    | tail _ h => exact TubePatch.smaller q (weak (RawSeamCheck.bounds R h).1)

private theorem first_scan (f : Value → Value) (xs : List Value) (s : Ordered xs)
    (h : findBad f xs=some x) :
    x∈xs ∧ ¬Same (f x) (atom 0) ∧
      ∀ y, y∈xs → lt y x → Same (f y) (atom 0) := by
  induction xs with
  | nil => exact nomatch h
  | cons z zs ih =>
    change (if sameBit (f z) (atom 0)=true then findBad f zs else some z)=some x at h
    by_cases good : sameBit (f z) (atom 0)=true
    · rw [if_pos good] at h
      obtain ⟨p,q,r⟩ := ih s.2 h
      refine ⟨.tail _ p,q,?_⟩
      intro y hy yx
      cases hy with
      | head _ => exact (sameBit_iff _ _).mp good
      | tail _ hy => exact r y hy yx
    rw [if_neg good] at h
    cases h
    refine ⟨.head _,fun e=>good ((sameBit_iff _ _).mpr e),?_⟩
    intro y hy yx
    cases hy with
    | head _ => exact False.elim (noLt (refl _) yx)
    | tail _ hy => exact False.elim (noLt (weak (s.1 y hy)) yx)

theorem first_prefix (p : Tree a b) (h : rejection p=some x) :
    lt a x ∧ lt x b ∧ ¬Same (prefixSum p x) (atom 0) ∧
      ∀ y, le a y → lt y x → Same (prefixSum p y) (atom 0) := by
  obtain ⟨m,bad,earlier⟩ := first_scan (prefixSum p) (sites p) (sorted p) h
  obtain ⟨ax,xb⟩ := RawSeamCheck.bounds p m
  refine ⟨ax,xb,bad,?_⟩
  intro y ay yx
  obtain ⟨z,zy,src,eq⟩ := RawSeamCheck.sample p ay (weak (TubePatch.smaller yx (weak xb)))
  rw [eq]
  cases src with
  | inl e => rw [e,GlobalSeamJumps.prefix_left];exact rfl
  | inr m => exact earlier z m (TubePatch.larger zy yx)

private theorem neutral (v : Value) : Same (add v (atom 0)) v := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [zeroTimes,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm v.d 1,Int.one_mul]

theorem interval_iff (p : Tree a b) :
    Same (increment (raw p) x y) (increment (normalized p) x y) ↔
      Same (prefixSum p x) (prefixSum p y) := by
  have law := GlobalSeamJumps.interval_identity p x y
  change Same _ (add (increment (raw p) x y) (increment (prefixSum p) x y)) at law
  constructor
  · intro h
    have g := same_trans (same_trans law.symm h.symm) (neutral _).symm
    have d := GaugeReplay.carryAdd g
      (show Same (OrientedCut.neg (increment (raw p) x y)) _ from rfl)
    have c := Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel
    exact ((ZeroSeamCriterion.offset_zero).mp
      (same_trans (c _ _).symm (same_trans d (c _ _)))).symm
  · intro h
    exact (same_trans law (same_trans (GaugeReplay.carryAdd rfl
      (ZeroSeamCriterion.offset_zero.mpr h.symm)) (neutral _))).symm

/-- Every earlier subinterval passes, and every interval ending at the rejected
    seam and starting before it fails. Queries use rational order, not a clock. -/
theorem earliest (p : Tree a b) (h : rejection p=some x) :
    lt a x ∧ lt x b ∧
    (∀ u v, le a u → le u v → lt v x →
      Same (increment (raw p) u v) (increment (normalized p) u v)) ∧
    (∀ u, le a u → lt u x →
      ¬Same (increment (raw p) u x) (increment (normalized p) u x)) := by
  obtain ⟨ax,xb,bad,z⟩ := first_prefix p h
  exact ⟨ax,xb,fun u v au uv vx=>(interval_iff p).mpr
    (same_trans (z u au (TubePatch.larger uv vx)) (z v (Spike.Stack.transV au uv) vx).symm),
    fun u au ux e=>bad (same_trans ((interval_iff p).mp e).symm (z u au ux))⟩

theorem finds_earliest (p : Tree a b) (h : check p=false) :
    ∃ x, rejection p=some x ∧ lt a x ∧ lt x b ∧
      (∀ y, le a y → lt y x →
        Same (increment (raw p) a y) (increment (normalized p) a y)) ∧
      ¬Same (increment (raw p) a x) (increment (normalized p) a x) := by
  obtain ⟨x,e,_,_,_⟩ := RawSeamCheck.rejects p h
  obtain ⟨ax,xb,ok,no⟩ := earliest p e
  exact ⟨x,e,ax,xb,fun y ay yx=>ok a y (refl _) ay yx,no a (refl _) ax⟩

#print axioms first_prefix
#print axioms interval_iff
#print axioms earliest
#print axioms finds_earliest
end FirstBadSeam
