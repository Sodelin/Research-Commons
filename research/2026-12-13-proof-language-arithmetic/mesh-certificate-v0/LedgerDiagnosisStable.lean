import LedgerOverlapPoint
set_option autoImplicit false
namespace LedgerDiagnosisStable
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval lift liftOther)
open AdjacentSplice (Same same_trans)
open ArbitraryTag (Table)
open LedgerPointwiseCert (Layout)
open LedgerCrossLayoutCheck (check sameExtent extent_iff pair rawMass)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open LedgerOverlapWitness (Report diagnose)
open LedgerPartitionSupport (vertex)
open OverlayGeometry (mass)

variable {G H J K : Value → Value → Prop} {p q P Q : Native}

def Values (A : Table G p) (C : Table J P) :=
  ∀ i,i<p.last → Same ⟨A.val i,A.S,A.pos⟩ ⟨C.val i,C.S,C.pos⟩

private theorem symSpan {a b : Native} (h : SameInterval a b) : SameInterval b a :=
  ⟨h.1.symm,h.2.symm⟩

private theorem transport {a b A B : Native} (a' : SameInterval a A) (b' : SameInterval b B) :
    SameInterval a b ↔ SameInterval A B :=
  ⟨fun h=>LedgerOverlayCocycle.span_compose (symSpan a') (LedgerOverlayCocycle.span_compose h b'),
    fun h=>LedgerOverlayCocycle.span_compose a' (LedgerOverlayCocycle.span_compose h (symSpan b'))⟩

private theorem Bool_ext {a b : Bool} (e : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Bool.noConfusion (e.mpr rfl))
  · exact False.elim (Bool.noConfusion (e.mp rfl))
  rfl

theorem extent_stable (l : Layout p P) (r : Layout q Q) : sameExtent p q=sameExtent P Q :=
  Bool_ext (extent_iff.trans ((transport l.span r.span).trans extent_iff.symm))

private theorem pair_iff (A : Table G p) (B : Table H q) (i j : Nat) :
    pair A B i j=true ↔ (0<rawMass p q i j → A.val i*B.S=B.val j*A.S) := by
  unfold pair
  split
  · next h => exact ⟨fun d _=>of_decide_eq_true d,fun e=>decide_eq_true (e h)⟩
  next h => exact ⟨fun _ z=>False.elim (h z),fun _=>rfl⟩

private theorem pos_four {a b c d : Int} (ab : a<b) (ad : a<d) (cb : c<b) (cd : c<d) :
    0<OverlayGeometry.overlap a b c d := by
  unfold OverlayGeometry.overlap
  by_cases hi : b<d <;> by_cases lo : c<a
  · rw [if_pos hi,if_pos lo,if_neg (noLt (weak ab))]
    exact (gap _ _).mp ab
  · rw [if_pos hi,if_neg lo,if_neg (noLt (weak cb))]
    exact (gap _ _).mp cb
  · rw [if_neg hi,if_pos lo,if_neg (noLt (weak ad))]
    exact (gap _ _).mp ad
  · rw [if_neg hi,if_neg lo,if_neg (noLt (weak cd))]
    exact (gap _ _).mp cd

private theorem compare_pair (p q : Native) (i j : Nat) :
    0<rawMass p q i j ↔
      lt (vertex p i) (vertex p (i+1)) ∧ lt (vertex p i) (vertex q (j+1)) ∧
      lt (vertex q j) (vertex p (i+1)) ∧ lt (vertex q j) (vertex q (j+1)) := by
  have own (a b : Nat) (p : Native) (d : Int) (dp : 0<d) :
      p.node a*d<p.node b*d ↔ lt (vertex p a) (vertex p b) := by
    dsimp only [lt,vertex]
    rw [timesComm (p.node a) d,timesComm (p.node b) d,
      timesComm (p.node a) p.stock,timesComm (p.node b) p.stock]
    exact ⟨fun h=>ltScale p.stockPos (ltUnscale dp h),
      fun h=>ltScale dp (ltUnscale p.stockPos h)⟩
  constructor
  · intro h
    obtain ⟨a,l,b,r⟩ := WindowGeometry.left_witness h
    exact ⟨(own _ _ p q.stock q.stockPos).mp (weakStrict a l),weakStrict a r,
      weakStrict b l,(own _ _ q p.stock p.stockPos).mp (weakStrict b r)⟩
  rintro ⟨a,b,c,d⟩
  exact pos_four ((own _ _ p q.stock q.stockPos).mpr a) b c ((own _ _ q p.stock p.stockPos).mpr d)

theorem pair_stable (l : Layout p P) (r : Layout q Q)
    (A : Table G p) (B : Table H q) (C : Table J P) (D : Table K Q)
    (a : Values A C) (b : Values B D) {i j : Nat} (hi : i<p.last) (hj : j<q.last) :
    pair A B i j=pair C D i j := by
  have a1 := l.nodes i (Nat.le_of_lt hi)
  have a2 := l.nodes (i+1) hi
  have b1 := r.nodes j (Nat.le_of_lt hj)
  have b2 := r.nodes (j+1) hj
  have pos := (compare_pair p q i j).trans ((Iff.intro
    (fun ⟨a,b,c,d⟩=>⟨GaugeReplay.carryLt a1 a2 a,GaugeReplay.carryLt a1 b2 b,
      GaugeReplay.carryLt b1 a2 c,GaugeReplay.carryLt b1 b2 d⟩)
    (fun ⟨a,b,c,d⟩=>⟨GaugeReplay.carryLt a1.symm a2.symm a,GaugeReplay.carryLt a1.symm b2.symm b,
      GaugeReplay.carryLt b1.symm a2.symm c,GaugeReplay.carryLt b1.symm b2.symm d⟩)).trans
    (compare_pair P Q i j).symm)
  apply Bool_ext
  refine (pair_iff A B i j).trans ((Iff.intro ?_ ?_).trans (pair_iff C D i j).symm)
  · intro v h
    exact same_trans (a i hi).symm (same_trans
      (show Same ⟨A.val i,A.S,A.pos⟩ ⟨B.val j,B.S,B.pos⟩ from v (pos.mpr h)) (b j hj))
  intro v h
  exact same_trans (a i hi) (same_trans
    (show Same ⟨C.val i,C.S,C.pos⟩ ⟨D.val j,D.S,D.pos⟩ from v (pos.mp h)) (b j hj).symm)

private theorem bad_not_pass (A : Table G p) (B : Table H q) {i j : Nat}
    (o : 0<rawMass p q i j) (bad : A.val i*B.S≠B.val j*A.S) :
    ¬pair A B i j=true := fun h=>bad ((pair_iff A B i j).mp h o)

theorem first_stable (l : Layout p P) (r : Layout q Q)
    {A : Table G p} {B : Table H q} {C : Table J P} {D : Table K Q}
    (a : Values A C) (b : Values B D)
    (u : LedgerOverlapWitness.Report A B) (v : LedgerOverlapWitness.Report C D)
    {i j k m : Nat} (x : LedgerOverlapWitness.witness u=some (i,j))
    (y : LedgerOverlapWitness.witness v=some (k,m)) : i=k ∧ j=m := by
  obtain ⟨_,hi,hj,op,neq,rows,cells⟩ := LedgerOverlapWitness.returned u i j x
  obtain ⟨_,hk,hm,op',neq',rows',cells'⟩ := LedgerOverlapWitness.returned v k m y
  have hkp : k<p.last := l.count.symm ▸ hk
  have hmq : m<q.last := r.count.symm ▸ hm
  have hJ : j<Q.last := r.count ▸ hj
  have bad := bad_not_pass A B op neq
  have bad' := bad_not_pass C D op' neq'
  have iEq : i=k := by
    cases Nat.lt_trichotomy i k with
    | inl t => exact False.elim (bad ((pair_stable l r A B C D a b hi hj) ▸ rows' i t j hJ))
    | inr t =>
      cases t with
      | inl e => exact e
      | inr z => exact False.elim (bad' ((pair_stable l r A B C D a b hkp hmq) ▸ rows k z m hmq))
  subst k
  refine ⟨rfl,?_⟩
  cases Nat.lt_trichotomy j m with
  | inl t => exact False.elim (bad ((pair_stable l r A B C D a b hi hj) ▸ cells' j t))
  | inr t =>
    cases t with
    | inl e => exact e
    | inr z => exact False.elim (bad' ((pair_stable l r A B C D a b hi hmq) ▸ cells m z))

private theorem scan_congr (f g : Nat → Bool) (n : Nat)
    (e : ∀ i,i<n → f i=g i) :
    LedgerCrossLayoutCheck.allBefore f n=LedgerCrossLayoutCheck.allBefore g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (LedgerCrossLayoutCheck.allBefore f n && f n)=(LedgerCrossLayoutCheck.allBefore g n && g n)
    rw [ih (fun i h=>e i (Nat.lt_trans h (Nat.lt_succ_self _))),e n (Nat.lt_succ_self _)]

theorem checker_stable (l : Layout p P) (r : Layout q Q)
    (A : Table G p) (B : Table H q) (C : Table J P) (D : Table K Q)
    (a : Values A C) (b : Values B D) : check A B=check C D := by
  unfold check
  rw [extent_stable l r]
  congr 1
  rw [←l.count]
  apply scan_congr
  intro i hi
  rw [←r.count]
  exact scan_congr _ _ _ (fun j hj=>pair_stable l r A B C D a b hi hj)

private theorem no_bad_with_pass {A : Table G p} {B : Table H q}
    (r : LedgerOverlapWitness.Report A B) {i j : Nat}
    (h : LedgerOverlapWitness.witness r=some (i,j)) (pass : check A B=true) : False := by
  obtain ⟨_,hi,hj,over,neq,_,_⟩ := LedgerOverlapWitness.returned r i j h
  obtain ⟨s,c⟩ := (LedgerCrossLayoutCheck.check_iff A B).mp pass
  exact neq (c i hi j hj over)

private theorem absent_pass {A : Table G p} {B : Table H q}
    (r : LedgerOverlapWitness.Report A B) (h : LedgerOverlapWitness.witness r=none)
    (s : sameExtent p q=true) : check A B=true := by
  cases r with
  | accepted y => exact y
  | extentMismatch n => exact False.elim (Bool.noConfusion (n.symm.trans s))
  | firstMismatch => exact False.elim (Option.noConfusion h)

theorem diagnosis_index_stable (l : Layout p P) (r : Layout q Q)
    (A : Table G p) (B : Table H q) (C : Table J P) (D : Table K Q)
    (a : Values A C) (b : Values B D) :
    LedgerOverlapWitness.witness (LedgerOverlapWitness.diagnose A B)=
      LedgerOverlapWitness.witness (LedgerOverlapWitness.diagnose C D) := by
  let u := LedgerOverlapWitness.diagnose A B
  let v := LedgerOverlapWitness.diagnose C D
  change LedgerOverlapWitness.witness u=LedgerOverlapWitness.witness v
  cases x : LedgerOverlapWitness.witness u with
  | none =>
    cases y : LedgerOverlapWitness.witness v with
    | none => rfl
    | some k =>
      obtain ⟨i,j⟩ := k
      have e := (LedgerOverlapWitness.returned v i j y).1
      have s := (extent_stable l r).symm ▸ extent_iff.mpr e
      have good := checker_stable l r A B C D a b ▸ absent_pass u x s
      exact False.elim (no_bad_with_pass v y good)
  | some k =>
    obtain ⟨i,j⟩ := k
    cases y : LedgerOverlapWitness.witness v with
    | none =>
      have e := (LedgerOverlapWitness.returned u i j x).1
      have s := extent_stable l r ▸ extent_iff.mpr e
      have good := (checker_stable l r A B C D a b).symm ▸ absent_pass v y s
      exact False.elim (no_bad_with_pass u x good)
    | some m =>
      obtain ⟨k,n⟩ := m
      obtain ⟨e,f⟩ := first_stable l r a b u v x y
      rw [e,f]

#print axioms checker_stable
#print axioms diagnosis_index_stable
#print axioms extent_stable
#print axioms pair_stable
#print axioms first_stable
end LedgerDiagnosisStable
