import GaugeReplay
set_option autoImplicit false
namespace GaugeReplay
open ModulusZone (Value)
open RelationalTail (Family Supply Lower Upper Late lower_cutoff Sep Below)
open SignedOrderCore PairArithmetic
open NamedGraph (constant)
open WindowSlope (le)
open GaugeWindow (increment)
open WeightedGauge (sums)
open CutAudit (lt)
open OrientedCut (neg)
variable {a b x y l u z p q : Value} {i j k : Int} {F : Family}
variable {P : Value → Family} {D : (Value → Prop) → (Value → Prop) → Family → Prop}
variable {n m : Nat} {r : Tree}

private theorem move (a b c : Int) : a≤b-c ↔ a+c≤b := by
  constructor
  · intro h
    have t := orderJoin h (refl c)
    rw [Int.sub_eq_add_neg,asc,comm (-c),inverse,Int.add_zero] at t
    exact t
  intro h
  have t := orderJoin h (refl (-c))
  rw [asc,inverse,Int.add_zero] at t
  exact t

private def bump (x : Value) (hi : 0<i) : Value :=
  ⟨x.d+x.v*i,x.d*i,mulPos x.pos hi⟩

private theorem shifted (hi : 0<i) : Sep i x y ↔ le (bump x hi) y := by
  unfold RelationalTail.Sep
  rw [timesSub]
  apply (move _ _ _).trans
  dsimp only [le,bump]
  constructor <;> intro h <;> simp only [distribute,distributeLeft,slide,switch,timesComm] at h ⊢ <;> exact h

private theorem sep_of_strict (h : lt x y) : Sep (x.d*y.d) x y := by
  have e := scale (mulPos x.pos y.pos)
    (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at e
  exact e

/-- The actual witnessed denominator suffices: there is no factor
    loss from passing to a weak upper enclosure. -/
theorem right_margin (s : Supply F) (hi : 0<i)
    (f : ∀ z, Late F n z → Sep i p z) (e : Below F (constant u)) : Sep i p u := by
  apply (shifted hi).mpr
  apply order
  intro bad
  have t := mulPos u.pos (bump p hi).pos
  obtain ⟨m,h⟩ := e _ t
  obtain ⟨z,hz⟩ := s (n+m)
  have b := (shifted hi).mp (f z (lower_cutoff (Nat.le_add_right _ _) hz))
  exact h z u (lower_cutoff (Nat.le_add_left _ _) hz) ⟨m,Nat.le_refl _,rfl⟩
    (CutMesh.right t b (sep_of_strict bad))

theorem left_margin (s : Supply F) (hj : 0<j)
    (g : ∀ z, Late F m z → Sep j z q) (e : Below (constant l) F) : Sep j l q := by
  apply OrientedCut.reflected.mp
  apply right_margin (OrientedCut.supply s) hj (n:=m)
  · intro z h
    obtain ⟨w,t,rfl⟩ := OrientedCut.late.mp h
    exact OrientedCut.reflected.mpr (g w t)
  intro k hk
  obtain ⟨t,h⟩ := e k hk
  refine ⟨t,?_⟩
  rintro z v hz ⟨_,_,a'⟩ bad
  change v=neg l at a'
  subst v
  obtain ⟨w,hw,rfl⟩ := OrientedCut.late.mp hz
  exact h _ _ ⟨t,Nat.le_refl _,rfl⟩ hw (OrientedCut.reflected.mp bad)

private theorem grow (hi : 0<i) (ik : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) ik)

theorem threshold (s : Supply (increment P a b)) (hi : 0<i) (hj : 0<j)
    (f : ∀ z, Late (increment P a b) n z → Sep i p z)
    (g : ∀ z, Late (increment P a b) m z → Sep j z q)
    (ik : i≤k) (jk : j≤k) (h : Valid P r a b) (c : check k (run r a b) = true) :
    accept k p q (run r a b) = true := by
  obtain ⟨lo,up⟩ := GaugeLedger.endpoint (enclosure h)
  obtain ⟨hk,_,_,narrow⟩ := (check_iff _).mp c
  have r' := grow hi ik (right_margin s hi f up)
  have l' := grow hj jk (left_margin s hj g lo)
  apply (accept_iff _ _ _).mpr
  refine ⟨c,?_,?_⟩
  · by_cases t : p.v*(run r a b).low.d < (run r a b).low.v*p.d
    · exact t
    exact False.elim (narrow (CutMesh.left hk (order t) r'))
  by_cases t : (run r a b).high.v*q.d < q.v*(run r a b).high.d
  · exact t
  exact False.elim (narrow (CutMesh.right hk (order t) l'))

#print axioms right_margin
#print axioms left_margin
#print axioms threshold

/-- One threshold works for every valid tree. Derivative, mesh,
    compactness and endpoint Cauchy are absent from this direction. -/
theorem eventual (s : Supply (increment P a b))
    (f : Lower (increment P a b) p) (g : Upper (increment P a b) q) :
    ∃ K : Int, 0<K ∧ ∀ k, K≤k → ∀ r, Valid P r a b →
      check k (run r a b) = true → accept k p q (run r a b) = true := by
  obtain ⟨i,hi,_,u⟩ := f
  obtain ⟨j,hj,_,v⟩ := g
  by_cases e : i<j
  · exact ⟨j,hj,fun _ w _ => threshold s hi hj u v (tri (weak e) w) w⟩
  exact ⟨i,hi,fun _ w _ => threshold s hi hj u v w (tri (order e) w)⟩

/-- Every genuine weighted reading admits a passing replay above the
    uniform threshold; the score is not changed by compilation. -/
theorem weighted (s : EndpointTest.Supplied P a b) (t : Supply (increment P a b))
    (f : Lower (increment P a b) p) (g : Upper (increment P a b) q) :
    ∃ K : Int, 0<K ∧ ∀ n z, K≤Int.ofNat n+1 → sums P D a b n z →
      ∃ r, Valid P r a b ∧ accept (Int.ofNat n+1) p q (run r a b) = true ∧ (run r a b).score=z := by
  obtain ⟨K,h,w⟩ := eventual t f g
  refine ⟨K,h,?_⟩
  intro n z e d
  obtain ⟨r,v,c,u⟩ := compile s d
  exact ⟨r,v,w _ e _ v c,u⟩

private theorem castLe (h : n≤m) : Int.ofNat n≤Int.ofNat m := by
  have v : Int.ofNat n+Int.ofNat (m-n)=Int.ofNat m := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat m-Int.ofNat n)
  rw [←v,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

/-- If cofinal weighted readings exist, every true threshold pair is
    witnessed at arbitrarily high precision by finite integer replay.
    Validity remains a separate proof obligation. -/
theorem criterion (s : EndpointTest.Supplied P a b) (t : Supply (increment P a b))
    (w : Supply (sums P D a b)) :
    (Lower (increment P a b) p ∧ Upper (increment P a b) q) ↔
      ∀ N : Nat, ∃ n z r, N≤n ∧ sums P D a b n z ∧ Valid P r a b ∧
        accept (Int.ofNat n+1) p q (run r a b) = true ∧ (run r a b).score=z := by
  constructor
  · rintro ⟨f,g⟩ N
    obtain ⟨K,h,u⟩ := weighted (D:=D) s t f g
    obtain ⟨i,e⟩ := oneRep h
    obtain ⟨z,n,hn,v⟩ := w (i+N)
    have a' : K≤Int.ofNat n+1 := by
      rw [e]
      exact castLe (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) hn))
    obtain ⟨r,l,a'',b'⟩ := u n z a' v
    exact ⟨n,z,r,Nat.le_trans (Nat.le_add_left _ _) hn,v,l,a'',b'⟩
  intro v
  obtain ⟨_,_,_,_,_,h,g,_⟩ := v 0
  obtain ⟨lo,hi,_⟩ := sound h g
  exact ⟨lo,hi⟩

#print axioms eventual
#print axioms weighted
#print axioms criterion
end GaugeReplay
